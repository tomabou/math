"""Finite fields for small exact experiments. No external packages are needed.

Elements are nonnegative integers. In GF(p^d) the base-p digits are the
coordinates in the power basis, with the constant term first. Inputs in GF(p)
therefore embed unchanged. All moduli are checked for irreducibility.
"""
from __future__ import annotations

from random import SystemRandom


def _is_prime(p):
    """Deterministic Miller-Rabin on unsigned 64-bit integers."""
    if p < 2 or p >= 2**64:
        return False
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if p % a == 0:
            return p == a
    odd, shift = p-1, 0
    while odd % 2 == 0:
        odd //= 2
        shift += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % p == 0:
            continue
        x = pow(a, odd, p)
        if x in (1, p-1):
            continue
        for _ in range(shift-1):
            x = x*x % p
            if x == p-1:
                break
        else:
            return False
    return True


def _trim(f):
    while f and not f[-1]:
        f.pop()
    return f


def _rem(f, g, p):
    f = list(f)
    inv = pow(g[-1], -1, p)
    while len(f) >= len(g):
        a = f[-1]*inv % p
        k = len(f)-len(g)
        for j, b in enumerate(g):
            f[j+k] = (f[j+k]-a*b) % p
        _trim(f)
    return f


def _times_mod(f, g, h, p):
    fg = [0] * (len(f)+len(g)-1)
    for i, a in enumerate(f):
        if a:
            for j, b in enumerate(g):
                fg[i+j] += a*b
    return _rem(_trim([a % p for a in fg]), h, p)


def _irreducible(h, p):
    """Reject iff h has a factor of degree at most floor(deg(h)/2)."""
    if not h[0]:
        return False
    x = [0, 1]
    for _ in range((len(h)-1)//2):
        y, e, x = x, p, [1]
        while e:
            if e & 1:
                x = _times_mod(x, y, h, p)
            e >>= 1
            if e:
                y = _times_mod(y, y, h, p)
        a = h
        b = x + [0, 0]
        b[1] = (b[1]-1) % p
        _trim(b)
        while b:
            a, b = b, _rem(a, b, p)
        if len(a) != 1:
            return False
    return True


class FieldSetupFailure(Exception):
    """No irreducible modulus was found within the fixed trial budget."""


class Field:
    """GF(p) or a checked finite extension with a monic modulus."""

    def __init__(self, p, modulus=None):
        if not _is_prime(p):
            raise ValueError("p must be a prime below 2**64")
        self.p = p
        self.modulus = None
        self.d = 1
        if modulus is not None:
            h = [int(c) % p for c in modulus]
            if len(h) < 3 or h[-1] != 1 or not _irreducible(h, p):
                raise ValueError("expected a monic irreducible modulus of degree >= 2")
            self.d = len(h)-1
            self.modulus = tuple(h)
        self.q = p**self.d
        if p == 2 and self.d > 1:
            self._bits = self._encode(self.modulus)

    @classmethod
    def large_enough(cls, p, minimum, rng=None, failure_bits=None):
        """Choose a verified modulus by rejection sampling if needed."""
        prime = cls(p)
        if minimum <= p:
            return prime
        if rng is None:
            rng = SystemRandom()
        d = 1
        while p**d < minimum:
            d += 1
        attempts = 0
        while failure_bits is None or attempts < 2*d*failure_bits:
            attempts += 1
            h = [rng.randrange(1, p)] + [rng.randrange(p) for _ in range(d-1)] + [1]
            if _irreducible(h, p):
                return cls(p, h)
        raise FieldSetupFailure

    def _digits(self, a):
        v = []
        while a:
            a, c = divmod(a, self.p)
            v.append(c)
        return v

    def _encode(self, v):
        a = 0
        for c in reversed(v):
            a = self.p*a + c
        return a

    def add(self, a, b):
        if self.p == 2:
            return a ^ b
        if self.d == 1 or (a < self.p and b < self.p):
            return (a+b) % self.p
        z, f = 0, 1
        while a and b:
            z += ((a+b) % self.p) * f
            a //= self.p
            b //= self.p
            f *= self.p
        return z + f*(a+b)

    def neg(self, a):
        if self.p == 2:
            return a
        if a < self.p:
            return (-a) % self.p
        return self._encode([(-c) % self.p for c in self._digits(a)])

    def mul(self, a, b):
        if self.d == 1 or (a < self.p and b < self.p):
            return a*b % self.p
        if a <= 1 or b <= 1:
            return a*b
        if self.p == 2:
            z = 0
            while b:
                if b & 1:
                    z ^= a
                b >>= 1
                a <<= 1
                if a >= self.q:
                    a ^= self._bits
            return z
        return self._encode(_times_mod(self._digits(a), self._digits(b),
                                       self.modulus, self.p))

    def inv(self, a):
        if a == 0:
            raise ZeroDivisionError("zero in finite field")
        if self.d == 1:
            return pow(a, -1, self.p)
        e, out = self.q - 2, 1
        while e:
            if e & 1:
                out = self.mul(out, a)
            e >>= 1
            if e:
                a = self.mul(a, a)
        return out


class Rationals:
    """Characteristic-zero field for small examples. Supply ints or Fractions."""
    p = 0

    @staticmethod
    def add(a,b):
        return a + b

    @staticmethod
    def neg(a):
        return -a

    @staticmethod
    def mul(a,b):
        return a*b

    @staticmethod
    def inv(a):
        from fractions import Fraction
        return Fraction(1,a)
