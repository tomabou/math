import WLMI.WideBits.Attempt
import WLMI.SetupHeight.Branches

/-! # A uniform polynomial for the entire very wide branch -/
noncomputable section
namespace WLMI.WideBits
open WLMI.Twin (tree Value Link base vec same inputLink inputValue asSum)
open WLMI.History WLMI.BodyHeight WLMI.Model WLMI.Height
open WLMI.PivotBits WLMI.PivotBits.TraceCheck
open WLMI.ProductBits.Ordinary
open WLMI.WeightBits WLMI.Setup
variable {b r n L : ℕ}

theorem trial (F : MM.Square) (hr : 0 < r) (hn : r ≤ n)
    (x : Input ℚ r n) (hd : Table rational (Matrix.of x.1) b)
    (hf : Table rational (Matrix.of x.2.1) b) :
    SafeShape (total F r b (Reduce.tiles r*r)) (Twin.code (Reduce.trial ℚ F hr hn))
      (inputValue x) := by
  intro ξ
  let d : Fin n := ⟨0,hr.trans_le hn⟩
  let A := Reduce.blockSorter ℚ d hr
  rw [← Twin.input_repr]
  exact attempt F hr hn (Reduce.tile_pos hr) (Reduce.group_pos hr) (Reduce.retained_bound hr n)
    A d (Twin.Proofs.WLMI.Reduce.blockSorter ℚ ℚ (base (@Eq ℚ)) d hr)
    (sorting d (Reduce.sortDepth r) (Reduce.width_pos hr) (Reduce.sorting_bound hr))
    (x,ξ) hd hf

def factor (F : MM.Square) := 10 + ProductBits.Fixed.rate F.rule*(ProductBits.Fixed.size F.rule+1)

theorem limit (F : MM.Square) (hr : r + 1 ≤ L) (hb : b ≤ L) :
    total F r b (Reduce.tiles r*r) ≤ factor F * L ^ 5 := by
  have hL : 0 < L := by omega
  have hrl : r ≤ L := by omega
  have hx : MM.root r ≤ L := (Nat.succ_le_succ (Nat.sqrt_le_self r)).trans hr
  have h₁ : L ≤ L^3 := Nat.le_self_pow (by decide) _
  have hh : L ≤ L^2 := Nat.le_self_pow (by decide) _
  have h₂ : r*r ≤ L^2 := by rw [sq]; gcongr
  have h₃ : L^2 ≤ L^3 := Nat.pow_le_pow_right hL (by decide)
  have h₄ : Reduce.tiles r*r ≤ L^3 := by
    unfold Reduce.tiles
    rw [pow_succ,sq]
    gcongr
  have h₅ : L^3 ≤ L^5 := Nat.pow_le_pow_right hL (by decide)
  have hi : 10*L^5 ≤ factor F * L^5 := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  have hp : fee F.rule r b ≤ factor F * L^5 := by
    unfold fee factor
    calc
      _ ≤ L^5 + L^5*ProductBits.Fixed.rate F.rule*(ProductBits.Fixed.size F.rule+1) := by
        gcongr <;> omega
      _ ≤ _ := by ring_nf; omega
  have hj : budget rational r b ≤ factor F * L^5 := by
    change r*(b+0+r) ≤ _
    calc
      _ ≤ L^2*(L^3+0+L^3) := by
        gcongr <;> omega
      _ ≤ 10*L^5 := by ring_nf; omega
      _ ≤ _ := hi
  have he : level (r*r) (b+b+Reduce.tiles r*r) ≤ factor F * L^5 := by
    let v := Reduce.tiles r*r
    change r*r*(b+b+v+0+r*r)+(b+b+v)+0+r*r ≤ _
    have hv : v ≤ L^3 := h₄
    calc
      _ ≤ L^2*(L^3+L^3+L^3+0+L^3)+(L^5+L^5+L^5)+0+L^5 := by
        gcongr <;> omega
      _ ≤ 10*L^5 := by ring_nf; omega
      _ ≤ _ := hi
  exact max_le (max_le hp he) (max_le hj hp)

theorem wide (R : Epilogue.Resources) : WideBound R (factor R.q) 5 := by
  intro r n hr hn _ A B w
  obtain ⟨hd,hf⟩ := inputTables (Matrix.of A) (Matrix.of B)
  exact (trial (b:=matrixBits A B) R.q hr hn (input A B w) hd hf).mono
    (limit R.q (by unfold inputBits; omega) (by unfold inputBits; omega))

theorem wide_exists (R : Epilogue.Resources) : ∃ M e, WideBound R M e :=
  ⟨_,_,wide R⟩

end WLMI.WideBits
