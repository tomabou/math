import Rank2.OnlineBatch.Tariff
import Rank2.OnlineBatch.Measure

/-! The observation table has one row for each packed header. As
soon as U is nonempty it also contains a whole line interval. These
two dimensions pay for the sum and product dictionaries created on
entry to a trial step, including those of the update on success. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {m c : ℕ} {C U : Type} [Fintype C] [Fintype U]

theorem tab_inner {I J : Type} [Fintype I] [Fintype J] {A B : Wire}
    (f : I → J → Code A B) (i : I) :
    AtLeast (Code.tab fun i => Code.tab (f i)) (Fintype.card J) := by
  intro K _ _ g x
  exact (AtLeast.tab (f i) g x).trans <|
    le_mass (fun j => ((Code.tab (f j)).run g x).work) i

theorem panel_price (hu : 0 < Fintype.card U) :
    AtLeast (Measure.render (C:=C) (U:=U) (T:=Line m))
      (max (Fintype.card (Measure.Width C U)) m) := by
  intro K _ _ g x
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hu
  unfold Measure.render Code.matrix
  apply max_le (AtLeast.tab _ g x)
  refine (show m ≤ Fintype.card (Line m) by simp [Line];omega).trans ?_
  exact tab_inner _ (Sum.inr u) g x

def panelHeaders (m : ℕ) (C U : Type) [Fintype C] [Fintype U] :=
  64*((2*Fintype.card C+1)*Fintype.card U+2*m+1)

theorem panelHeaders_le (hu : 0 < Fintype.card U) :
    panelHeaders m C U ≤ 256 * max (Fintype.card (Measure.Width C U)) m + 0 := by
  rw [panelHeaders]
  simp only [Measure.Width,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Nat.add_mul,one_mul,Nat.mul_comm 2 (Fintype.card C)]
  omega

@[noinline,nospecialize] def rendered [Address C] [Address U] [Listing C] [Listing U]
    (hu : 0 < Fintype.card U) (hc : fee C+2*fee U+275 ≤ c) :
    EC (Measure.render (C:=C) (U:=U) (T:=Line m)) c (fee C+2*fee U+5) := by
  let r := render (C:=C) (U:=U) (T:=Line m) (c:=c-256)
    (by change _+3+16 ≤ c-256;omega)
  exact (r.headers (d:=256) (b:=0) (panelHeaders m C U) (panel_price hu)
    (panelHeaders_le hu)).mono (by omega) le_rfl

end Rank2.Online.Batch
