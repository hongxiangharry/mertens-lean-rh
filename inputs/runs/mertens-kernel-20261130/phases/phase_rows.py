"""Generate exact-rational witnesses for MertensPhase.Row.Check."""
from dataclasses import dataclass
from fractions import Fraction
from math import ceil, floor


PI_LOWER = Fraction("3.14159265358979323846")
PI_UPPER = Fraction("3.14159265358979323847")


@dataclass(frozen=True)
class PhaseRow:
    turns: int
    cosine: bool
    negative: bool
    phase: Fraction
    error: Fraction
    sine_upper: Fraction
    lower: Fraction

    def lean(self):
        """Serialize the row as a Lean record of type MertensKernel.Phase.Row."""
        return (
            f"{{ turns := {self.turns}, cosine := {str(self.cosine).lower()}, "
            f"negative := {str(self.negative).lower()}, phase := {lean_ratio(self.phase)}, "
            f"error := {lean_ratio(self.error)}, sineUpper := {lean_ratio(self.sine_upper)}, "
            f"lower := {lean_ratio(self.lower)} }}"
        )


def lean_ratio(value):
    value = Fraction(value)
    return str(value.numerator) if value.denominator == 1 else f"({value.numerator}/{value.denominator})"


def make_row(lo, hi, u, k, *, digits=12):
    """Enclose the score of an ordinate in [lo, hi] at the rational log midpoint u."""
    lo, hi, u, k = map(Fraction, (lo, hi, u, k))
    if not (0 < lo <= hi and 0 <= u and 0 < k and digits >= 1):
        raise ValueError("Expected a positive ordered zero bracket and exponent, a nonnegative log, and positive precision")
    scale = 10**digits
    phase_lo, phase_hi = lo * u, hi * u
    quarters = round(2 * (phase_lo + phase_hi) / (PI_LOWER + PI_UPPER))
    turns, quadrant = divmod(quarters, 4)
    cosine = bool(quadrant % 2)
    negative = quadrant >= 2
    res_lo = phase_lo - quarters * PI_UPPER / 2
    res_hi = phase_hi - quarters * PI_LOWER / 2
    q = Fraction(round((res_lo + res_hi) * scale / 2), scale)
    e = Fraction(ceil(max(q - res_lo, res_hi - q) * scale), scale)
    if cosine:
        polynomial = 1 - q**2 / 2
        remainder = abs(q)**4 * Fraction(5, 96)
    else:
        polynomial = q - q**3 / 6
        remainder = abs(q)**5 / 100
    if negative:
        polynomial = -polynomial
    sine_upper = min(Fraction(1), Fraction(ceil((polynomial + remainder + e) * scale), scale))
    lower = max(Fraction(0), Fraction(floor(((1 - sine_upper) / hi - (1 / lo**2 + 2 / k)) * scale), scale))
    return PhaseRow(turns, cosine, negative, q, e, sine_upper, lower)
