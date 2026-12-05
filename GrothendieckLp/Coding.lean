import Mathlib.Logic.Equiv.Defs
import Init.Data.BitVec.Lemmas
import Init.Data.List.OfFn

/-! # Binary coding of the Boolean cube

The least significant bit is coordinate zero. Reading the binary digits is inverse
to the code and flipping a singleton coordinate acts by natural-number XOR. -/

namespace GrothendieckLp

/-- The natural-number index of a cube vertex, with coordinate zero least significant. -/
def cubeCode {n : ℕ} (v : Fin n → Bool) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn v)).toNat

theorem cubeCode_lt {n : ℕ} (v : Fin n → Bool) : cubeCode v < 2 ^ n := by
  simpa only [cubeCode, List.length_ofFn] using (BitVec.ofBoolListLE (List.ofFn v)).isLt

theorem testBit_cubeCode {n : ℕ} (v : Fin n → Bool) (k : ℕ) :
    (cubeCode v).testBit k = if h : k < n then v ⟨k, h⟩ else false := by
  simp only [cubeCode, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split <;> rfl

/-- Binary coding identifies the cube with the first `2^n` natural numbers. -/
def cubeCodeEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun v := ⟨cubeCode v, cubeCode_lt v⟩
  invFun x j := x.val.testBit j.val
  left_inv v := by
    funext j
    simp [testBit_cubeCode, j.isLt]
  right_inv x := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases h : k < n
    · simp [testBit_cubeCode, h]
    · have hp : x.val < 2 ^ k := Nat.lt_of_lt_of_le x.isLt
          (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt h))
      simp [testBit_cubeCode, h, Nat.testBit_lt_two_pow hp]

@[simp] theorem cubeCodeEquiv_val {n : ℕ} (v : Fin n → Bool) :
    (cubeCodeEquiv n v).val = cubeCode v := rfl

/-- Changing coordinate `j` is precisely XOR with the mask `2^j`. -/
theorem cubeCode_flip {n : ℕ} (v : Fin n → Bool) (j : Fin n) :
    cubeCode (fun i => if i = j then !(v i) else v i) = cubeCode v ^^^ (2 ^ j.val) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, Nat.testBit_two_pow, testBit_cubeCode, testBit_cubeCode]
  by_cases hk : k < n
  · simp only [dif_pos hk]
    by_cases h : j.val = k
    · subst k
      simp
    · have h' : (⟨k, hk⟩ : Fin n) ≠ j := fun e => h (congrArg Fin.val e).symm
      simp [h, h']
  · have h' : j.val ≠ k := fun e => hk (e ▸ j.isLt)
    simp [hk, h']

end GrothendieckLp
