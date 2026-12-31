import Rank2.OnlineBatch.Narrow
import Rank2.Large.Tester

/-! Column selection with a materialized length. The count is paid by
the outer transposition loop in the source procedure. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {T I : Type} [Fintype T] [Fintype I] {d m c : ℕ}
    [Address I] [Address T] [DecidableEq T] [Listing I] [Listing T]

structure Measured (T : Type) where
  items : Finset T
  size : ℕ
  exact : size = items.card

def measured (D : Finset T) : Run (Measured T) :=
  let t := measure D
  ⟨⟨D,t.val,by simp only [t,measure_eq,Run.step]⟩,t.work+16,t.peak⟩

omit [Address T] [DecidableEq T] [Listing T] in
theorem measured_work (D : Finset T) :
    (measured D).work ≤ listCost 2 (Fintype.card T) := by
  have hl : 16 ≤ listCost 1 D.card := by
    have h := Nat.mul_le_mul_right (D.card+1) (show 2 ≤ limit D.card by unfold limit;omega)
    rw [listCost,Nat.mul_assoc 512]
    omega
  apply le_trans _ (Listing.listCost_mono 2 D.card_le_univ)
  have h := measure_work D
  rw [listCost,Nat.two_mul]
  simp only [measured,listCost] at *
  omega

theorem shrink_price :
    Toll (Dense.shrink (I:=I) (T:=T)) (Fintype.card T) := by
  let e := denseAll (E:=T) (c:=3*fee T+2*fee I+16) ∅ I le_rfl
  have hu : AtLeast (Code.tr (I:=I) (J:=T)) (Fintype.card T) := AtLeast.tab _
  have hv : Toll (Dense.run Finset.univ (ordered (Finset.univ : Finset I)) (∅ : Finset T)) 0 :=
    e.passes
  exact @Toll.runOn _ _ _ _ _ _ _ _ hv hu

@[macro_inline] def selectSized (hc : 3*fee T+2*fee I+16 ≤ c := by decide) :
    EF' ((Dense.shrink (I:=I) (T:=T)).map id) Measured.items (c+2) (fee I+fee T+13) :=
  EF'.transform (shrink hc) measured (fun _ => rfl) measured_work
    (fun _ => by simp only [measured,measure_eq,Run.step]) shrink_price.finish

end Rank2.Online.Batch
