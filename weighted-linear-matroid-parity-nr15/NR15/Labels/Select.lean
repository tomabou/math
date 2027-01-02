import NR15.Height.Total
import NR53.TieLabPieceSigns
import NR53.DieTable
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Labels

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Skew Finset
open scoped symmDiff
variable {F : Type} [Field F] {n r p h : ℕ} {S T : Selection r} {A : Mat F r p}
  {L : Prices r h} {c w : Fin p → ℤ} {J K U V : Selection p} {a : Layout p S n}
  {π ρ q s : Fin n → ℤ} {α β : Spin.Structure (Fin n)}
  {P : FamilyOut F (Fin n)} {b : Bool} {X Y : List (Fin n)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M N C : Matrix (Fin n) (Fin n) F} {H : Form F (Fin n → F)}

theorem uniform (e : Built b α π q s P B) (f : ∀ V, α.Closed (a.order V))
    (u : Pick α X) (k : Fin p) :
    a.leg (k,false) ∈ X ↔ a.leg (k,true) ∈ X := by
  induction e generalizing X with
  | void => cases u; simp
  | @pair i j _ _ _ d v g =>
    cases u with
    | empty => simp
    | full =>
      classical
      let _ : NeZero n := ⟨Nat.ne_zero_of_lt (a.leg (k,true)).isLt⟩
      have w := Repair.Actual.Forest.paired (Built.pair (F:=F) (r:=b) d v g) f k
      simpa only [Spin.Structure.zone,Set.mem_insert_iff, Set.mem_singleton_iff,List.mem_cons,
        List.not_mem_nil,or_false] using w
  | merge _ _ _ l r =>
    cases u with
    | both v w =>
      rw [List.mem_append,List.mem_append]
      exact or_congr (l (fun V => (f V).1) v) (r (fun V => (f V).2) w)
  | raise _ _ _ _ _ _ _ _ _ h =>
    cases u with
    | high v => exact h f v
  | adjust _ _ _ h => exact h f u

theorem select (g : Aligned a α) (e : Built b α π q s P B) (u : Pick α X) :
    ∃ V, X.Perm (a.order V) := by
  let Z := univ.filter (fun k => a.leg (k,false) ∈ X)
  refine ⟨Z,(List.perm_ext_iff_of_nodup (e.distinct u)
    (legs_nodup a.pair (nodup_toList _) _)).mpr ?_⟩
  intro i
  change i ∈ X ↔ i ∈ a.order Z
  rw [a.real]
  constructor
  · intro h
    have m := u.belongs _ h
    rw [g.zone] at m
    obtain ⟨⟨k,t⟩,rfl⟩ := m
    refine ⟨k,mem_filter.mpr ⟨mem_univ _,?_⟩,t,rfl⟩
    cases t
    · exact h
    · exact (uniform e g.closed u k).mpr h
  rintro ⟨k,z,t,rfl⟩
  cases t
  · exact (mem_filter.mp z).2
  · exact (uniform e g.closed u k).mp (mem_filter.mp z).2

theorem ordered (g : Aligned a α) (e : Built b α π q s P B) (V : Selection p) :
    ∃ Y, Pick α Y ∧ Y.Perm (a.order V) :=
  e.ordered (g.closed _) (legs_nodup a.pair (nodup_toList _) _) (g.real _)


end NR15.Labels
