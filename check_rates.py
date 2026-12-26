"""Exact rational checks for the explicit sufficient monitoring rates."""
from fractions import Fraction as F
from math import factorial
def exp_bounds(a):
    assert 0<a<8
    t=sum(a**j/factorial(j) for j in range(7))
    return t,t+a**7/(factorial(7)*(1-a/8))
a,b=exp_bounds(F(1,2))
assert a>F(1000,607) and b<F(33,20)
a,b=exp_bounds(F(37,125))
assert b<F(269,200)
A=F(269,200)
def y(x):return F(693,200)/(x-F(33,32))
for j in (1,2,3,4):assert (1+A*y(16*j))**j < F(4,3)
assert 5*y(80)*A<F(37,125)
assert y(F(105,4))<F(11,80) and F(80,69)**2<A
assert F(21,20)*(F(607,1000)+F(69,200))<1
assert 2*(A-1)/(1-F(20,21))==F(1449,100)
print('Signed count, graph and chain coefficients verified.')
for n,z,d,k in [(2016,F(1,28),F(777,500),F(249,100)),(1200,F(1,21),F(777,500),F(5,2)),(464,F(3,40),F(311,200),F(253,100))]:
    assert z*z>=F(5,2*n)
    assert exp_bounds(F(11,25)+F(1,2*n))[1]<d
    assert (d+z/(2*(1-z)))**2 < k*k*F(2,5)
    print('Noise coefficient',str(k),'verified for squared length product <= 1/'+str(n))
assert F(249,50)**2 < F(4,9)*56
assert 336*6==2016
assert F(139,100)>F(20,17)**2
x=F(3,40)
assert F(5,2)**2 < 1200*(x-x*x/2)**2 and F(5,2)**2*14**2>1200
z=F(39,239)
assert F(253,50)**2 < 464*(2*(z+z**3/3)/F(139,100))**2
assert F(253,50)**2*9**2>4*464
print('The cubic criterion and both affine rate bounds verified.')
