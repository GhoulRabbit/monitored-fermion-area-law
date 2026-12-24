"""Recompile the local Lean sources and audit the named theorems."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait


def names(text):
    ns = []
    result = []
    for line in text.splitlines():
        if line.startswith('namespace '):
            ns.append(line.split()[1])
        elif line.startswith('end ') and ns and line.split()[1] == ns[-1]:
            ns.pop()
        m = re.match(r"^(?:@\[[^\]]+\]\s+)?(?:noncomputable )?(theorem|lemma|def|abbrev|structure|inductive)\s+([^\s:(\[{]+)", line)
        if m:
            result.append((m[1], '.'.join([*ns, m[2]])))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--report", type=Path, default=Path("verification.txt"))
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    sources = {'.'.join(p.relative_to(root).with_suffix('').parts): p
               for p in sorted(root.glob("Monitoring/**/*.lean"))}
    sources["Monitoring"] = root / "Monitoring.lean"
    if not sources:
        raise RuntimeError("No Lean sources found")
    counts = {"theorems": 0, "definitions": 0}
    queries = {}
    dependencies = {}
    captured = {p: p.read_bytes() for p in sources.values()}
    for name, path in sources.items():
        code = captured[path].decode("utf-8")
        if re.search(r"\b(sorry|admit|unsafe|axiom|sorryAx|native_decide)\b", code):
            raise ValueError(name)
        queries[name] = names(code)
        if name != "Monitoring" and not queries[name]:
            raise ValueError(name + ": no audit queries")
        for kind, _ in queries[name]:
            counts["theorems" if kind in ("theorem", "lemma") else "definitions"] += 1
        imports = re.findall(r"^import\s+(\S+)", code, re.M)
        dependencies[name] = set(imports).intersection(sources)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    if "version 4.19.0," not in version:
        raise RuntimeError(version)
    search = [Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    external = [p for p in search if p != root and not p.is_relative_to(root / ".lake" / "build")
                and not any((p / (module.replace(".", "/") + ".olean")).exists() for module in sources)]
    if not any((p / "Mathlib").is_dir() for p in external):
        parser.error("Run with lake env, or put the pinned mathlib build on LEAN_PATH.")
    checked = {}
    with tempfile.TemporaryDirectory(prefix="monitoring-lean-") as tmp:
        src, obj = Path(tmp)/"src", Path(tmp)/"obj"
        (src/"Monitoring").mkdir(parents=True)
        (obj/"Monitoring").mkdir(parents=True)
        environment = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [obj, *external])))
        for path in sources.values():
            (src / path.relative_to(root)).write_bytes(captured[path])

        def compile_one(name):
            path = sources[name]
            rel = path.relative_to(root)
            cmd = [args.lean, "-j", "2", "-DwarningAsError=true", "-o", str(obj / rel.with_suffix(".olean")), str(rel)]
            proc = subprocess.run(cmd, cwd=src, env=environment, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
            if proc.returncode:
                raise RuntimeError(name + "\n" + proc.stdout)
            digest = hashlib.sha256(captured[path]).hexdigest()
            header = rel.as_posix() + "  SHA-256 " + digest
            if name != "Monitoring":
                return [header]
            expected = dict((q,k) for values in queries.values() for k,q in values)
            for required in (
                    "Monitoring.history_bound",
                    "Monitoring.Clifford.test",
                    "Monitoring.deterministic",
                    "Monitoring.chain_white",
                    "Monitoring.graph_white",
                    "Monitoring.Expansion.row",
                    "Monitoring.area_law",
                    "Monitoring.product_area_law",
                    "Monitoring.graph_area",
                    "Monitoring.graph_large_order",
                    "Monitoring.one_leg",
                    "Monitoring.exterior_mean",
                    "Monitoring.tail_bound",
                    "Monitoring.arbitrary_bound",
                    "Monitoring.sum_marked",
                    "Monitoring.real_transport",
                    "Monitoring.swap_moment",
                    "Monitoring.opposite_signs",
                    "Monitoring.occupied_generating",
                    "Monitoring.compare_vectors",
                    "Monitoring.occupation_moment",
                    "Monitoring.excitation_mean",
                    "Monitoring.mean_excess",
                    "Monitoring.two_copy_bound",
                    "Monitoring.trajectory_moment",
                    "Monitoring.renyi_le_half",
                    "Monitoring.arbitrary_swap_value",
                    "Monitoring.even_swap_value",
                    "Monitoring.physical_swap",
                    "Monitoring.schmidt_spectrum",
                    "Monitoring.polar_data",
                    "Monitoring.regional_conservation",
                    "Monitoring.concrete_relations",
                    "Monitoring.outcome_conservation",
                    "Monitoring.component_mark",
                    "Monitoring.MarkPath.vanish",
                    "Monitoring.MarkPath.insert_at",
                    "Monitoring.MarkPath.rotation",
                    "Monitoring.MarkPath.boost_bound",
                    "Monitoring.flow_quarter",
                    "Monitoring.flow_real",
                    "Monitoring.instrument_majorant",
                    "Monitoring.vectorBound.recorded",
                    "Monitoring.instrument_twin",
                    "Monitoring.vectorBound.fresh",
                    "Monitoring.record_pair_price",
                    "Monitoring.recordPrice.step",
                    "Monitoring.parity_price",
                    "Monitoring.isolated_odd",
                    "Monitoring.twin_odd_price",
                    "Monitoring.expand_components",
                    "Monitoring.grouped_history",
                    "Monitoring.marks_of_histories",
                    "Monitoring.bit_through",
                    "Monitoring.input_swap",
                    "Monitoring.history_moment",
                    "Monitoring.gram_trace_power",
                    "Monitoring.measurable_spectral_renyi",
                    "Monitoring.history_moment_measurable",
                    "Monitoring.entrywise.entropy",
                    "Monitoring.compact_lift",
                    "Monitoring.Frame.normal_selection",
                    "Monitoring.Frame.measurable_normal_form",
                    "Monitoring.Frame.measurable_majorana_form",
                    "Monitoring.Frame.majorana_normal_form",
                    "Monitoring.Frame.measurable_quadratic_normal_form",
                    "Monitoring.Frame.measurable_quadratic_limit",
                    "Monitoring.TimeGrid.compare_increment",
                    "Monitoring.TimeGrid.localBounds.compare",
                    "Monitoring.TimeGrid.reaches.bound",
                    "Monitoring.TimeGrid.reaches.limit",
                    "Monitoring.TimeGrid.localGrid.reaches_grid",
                    "Monitoring.Frame.measurable_grid_normal_form",
                    "Monitoring.Frame.local_grid_normal_form",
                    "Monitoring.Clip.power_add",
                    "Monitoring.Clip.physical_cost",
                    "Monitoring.Clip.measured_tail",
                    "Monitoring.Sector.degree_weight",
                    "Monitoring.Sector.sector_average",
                    "Monitoring.Sector.entropy_of_ratio",
                    "Monitoring.Sector.double_flip",
                    "Monitoring.Sector.frame_fold",
                    "Monitoring.Sector.flip_pair",
                    "Monitoring.Sector.larger_price",
                    "Monitoring.Sector.flip_average",
                    "Monitoring.Sector.witness_cost",
                    "Monitoring.Sector.row_readout",
                    "Monitoring.Sector.one_leg_transfer",
                    "Monitoring.Sector.complete.probability",
                    "Monitoring.Sector.first_moment",
                    "Monitoring.Sector.entropy_transfer",
                    "Monitoring.Sector.uniform_frame",
                    "Monitoring.Covariance.cut_error",
                    "Monitoring.Covariance.projection_square",
                    "Monitoring.Covariance.reference_entropy",
                    "Monitoring.Covariance.discrepancy_mean",
                    "Monitoring.Covariance.input_bound",
                    "Monitoring.Covariance.paired_axes",
                    "Monitoring.Covariance.plane_entropy",
                    "Monitoring.Covariance.insertion_project",
                    "Monitoring.Covariance.parity_reduced",
                    "Monitoring.Covariance.column_equation",
                    "Monitoring.Covariance.balance",
                    "Monitoring.Covariance.weights_of_axes",
                    "Monitoring.Covariance.vacuum_identity",
                    "Monitoring.Covariance.vacuum_one",
                    "Monitoring.Covariance.vacuum_all",
                    "Monitoring.Covariance.integrated_order",
                    "Monitoring.Covariance.area_of_rows",
                    "Monitoring.Components.finite_chain",
                    "Monitoring.Components.chain_bound",
                    "Monitoring.Components.Family.total",
                    "Monitoring.Components.Family.cap",
                    "Monitoring.Components.row_cost",
                    "Monitoring.Components.sector_sum",
                    "Monitoring.Components.rowEstimate.boundary_bound",
                    "Monitoring.Components.spatial.boundary_bound",
                    "Monitoring.Components.mean_leg",
                    "Monitoring.Components.spatial.mean",
                    "Monitoring.Components.rowEstimate.power",
                    "Monitoring.Components.temporal.bound",
                    "Monitoring.Components.reduced_cost",
                    "Monitoring.Components.oneLeg_cost",
                    "Monitoring.Pure.preserves",
                    "Monitoring.Pure.pure_chain",
                    "Monitoring.Pure.approx_iff",
                    "Monitoring.Pure.spectrum",
                    "Monitoring.Approximation.converges.pure",
                    "Monitoring.Approximation.converges.arbitrary",
                    "Monitoring.Approximation.converges.born",
                    "Monitoring.Approximation.strong.complete",
                    "Monitoring.Approximation.pass_cost",
                    "Monitoring.Approximation.grid.strong",
                    "Monitoring.Approximation.words.normal",
                    "Monitoring.Approximation.converges.leg",
                    "Monitoring.Approximation.converges.normal",
                    "Monitoring.Approximation.grid.pure",
                    "Monitoring.Approximation.grid.arbitrary",
                    "Monitoring.Approximation.converges.row",
                    ):
                kind = "def" if required == "Monitoring.marks_of_histories" else "theorem"
                if expected.get(required) != kind:
                    raise ValueError("Missing or mistyped declaration: " + required)
            if len(expected) != sum(map(len, queries.values())):
                raise RuntimeError("Duplicate names in audit")
            audit = src/"CheckAxioms.lean"
            audit.write_text("import Monitoring\n" + "".join("#print axioms "+s+"\n" for s in sorted(expected)),
                             encoding="utf-8")
            proc = subprocess.run([args.lean, "-j", "2", "-DwarningAsError=true", audit.name],
                                  cwd=src, env=environment, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
            if proc.returncode:
                raise RuntimeError(proc.stdout)
            audits = []
            for theorem, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", proc.stdout):
                used = {a.strip() for a in axioms.split(",") if a.strip()}
                if not used.issubset(allowed):
                    raise RuntimeError(theorem + " uses " + str(used - allowed))
                audits.append(theorem + " [" + ", ".join(sorted(used)) + "]")
            audits.extend(t + " []" for t in re.findall(r"'([^']+)' does not depend on any axioms", proc.stdout))
            if sorted(a.split()[0] for a in audits) != sorted(expected):
                raise RuntimeError("Missing or duplicate audit names\n" + proc.stdout)
            return [header, "", *(expected[a.split()[0]]+" "+a for a in sorted(audits))]

        pending = set(sources)
        running = {}
        with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
            while pending or running:
                for name in sorted(pending.copy()):
                    if dependencies[name] <= checked.keys():
                        running[pool.submit(compile_one, name)] = name
                        pending.remove(name)
                if not running:
                    raise RuntimeError("Cyclic local imports " + str(pending))
                finished, _ = wait(running, return_when=FIRST_COMPLETED)
                for future in finished:
                    name = running.pop(future)
                    checked[name] = future.result()
                    print("Verified " + name, flush=True)

    report = [version, "All local modules rebuilt in an empty object directory.",
              "Dependency and toolchain pins are in lakefile.toml and lean-toolchain.",
              "Compiler option: -DwarningAsError=true", ""]
    for name in sorted(checked, key=lambda n: (n == "Monitoring", n)):
        report.extend(checked[name])
    report.extend(["", f"{len(checked)-1} proof modules and one aggregate import passed.",
                   f"{counts['theorems']} theorems, {counts['definitions']} definitions, abbreviations, structures and inductive types.", "Exit status 0."])
    if any(p.read_bytes() != data for p, data in captured.items()) or set(
            root.glob("Monitoring/**/*.lean")) | {root/"Monitoring.lean"} != set(captured):
        raise RuntimeError("Lean sources were changed while compiling")
    args.report.write_text("\n".join(report) + "\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
