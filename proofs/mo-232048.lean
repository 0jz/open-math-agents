import OMAStatements.S_mo_232048
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232048.main := by
  rintro ⟨y, hy⟩
  have h := congrArg PowerSeries.order (sub_eq_zero.mp hy)
  simp only [PowerSeries.order_pow, PowerSeries.order_X, nsmul_eq_mul, mul_one] at h
  cases he : y.order with
  | top => simp [he] at h
  | coe n =>
    rw [he] at h
    norm_cast at h
    omega
