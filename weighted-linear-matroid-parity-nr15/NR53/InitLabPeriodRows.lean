import NR53.InitLabPeriodTables
import NR53.BandsPath
import NR53.RestartDepot

/-! A cut name covers exactly its level cell. The saved endpoint prices have the same values as the real interpretation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Phys.Bands Phys.Bands.Level
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
    {n D d e u r m N t : ℕ} {x : Cabinet F} {h : Pile F} {i j k a b : Fin n}
open Matrix Skew Skew.Hubs Wedge
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {s : Fin n → ℤ} {B : Plate F n} {P : FamilyOut F (Fin n)}
variable {H : ℕ}
open Tables
open scoped Classical

theorem owner_at (i : Fin n) :
    owners (tables n r D H x) i.val = cutName n D x i.val :=
  tab_in _ _ i.isLt

theorem depth_at (i : Fin n) :
    depths (tables n r D H x) i.val = cutDepth D (x.2 i.val) := by
  simp only [depths,tables,tab_in _ _ i.isLt,point]

theorem Verified.member_data (q : Verified x C root s)
    (c : Cut x D d j) (g : i ∈ cell x d j) (r H : ℕ) :
    let w := tables n r D H x
    depths w i.val = d ∧ owners w i.val = j.val ∧
    totals w i.val = pathLength (x.2 i.val) d ∧
    outs w i.val = outside x d i ∧ ins w i.val = outside x (d+1) i := by
  obtain ⟨_,e,t⟩ := q.members c g
  simp only [depths,owners,totals,outs,ins,tables,tab_in _ _ i.isLt,point,e,t,outside,true_and]

theorem virtual_at (q : Verified x C root s) :
    virtualMask (tables n r D H x) j.val = true ↔
      (∃ d, Cut x D d j) ∧ 4*H ≤ populations (tables n r D H x) j.val := by
  let a := tables n r D H x
  change heavy n H (owners a) (populations a) j.val = true ↔ _
  rw [heavy,tab_in _ _ j.isLt,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    owner_at,q.root_iff]

/-! Counting the row prefix gives exactly the physical row set of each cut branch. -/
section
open Nested.Seats

def branchRows (r : ℕ) (x : Cabinet F) (d : ℕ) (j : Fin n) :=
  (Bands.rows (rowBits n r) (cell x d j)).card

theorem row_count (q : Verified x C root s) (c : Cut x D d j) (l : r ≤ n) (H : ℕ) :
    populations (tables n r D H x) j.val = branchRows r x d j := by
  change (counts (owners (tables n r D H x)) r).1 j.val = _
  rw [hist,freq,branchRows]
  symm
  apply card_bij (fun i _ => i.val)
  · intro i h
    obtain ⟨g,a⟩ := Bands.in_rows.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (of_decide_eq_true a),by rw [owner_at,q.by_cut c];exact g⟩
  · intro i _ k _ h
    exact Fin.ext h
  intro a w
  obtain ⟨b,z⟩ := mem_filter.mp w
  have p := mem_range.mp b
  let i : Fin n := ⟨a,p.trans_le l⟩
  refine ⟨i,Bands.in_rows.mpr ⟨(q.by_cut c).mp ?_,decide_eq_true p⟩,rfl⟩
  exact (owner_at (x:=x) (r:=r) (H:=H) (D:=D) i).symm.trans z

def Virtual (r H : ℕ) (x : Cabinet F) (D d : ℕ) (j : Fin n) :=
  Cut x D d j ∧ 4*H ≤ branchRows r x d j

theorem virtual_iff (q : Verified x C root s) (l : r ≤ n) :
    virtualMask (tables n r D H x) j.val = true ↔ ∃ d, Virtual r H x D d j := by
  rw [virtual_at q]
  constructor
  · rintro ⟨⟨d,c⟩,h⟩
    exact ⟨d,c,by rwa [← row_count q c l]⟩
  rintro ⟨d,c,h⟩
  exact ⟨⟨d,c⟩,by rwa [row_count q c l]⟩

end

end NR53.Branched.Rescan.Period
