import NR53.RegistryFree
import NR53.PackSeal

/-! The actual array of terminal pointers supplies every child entry, including the dimensional bounds for the collector. Address zero has been reserved for this call. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset Recovery
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
open Skew Skew.Hubs Wedge Wedge.Recover Front
variable {n p : ℕ} {U H : Type} [Fintype U] [Fintype H]
  {D : Family F (Fin n) U} {R : Hubs D H} {g : Fin n → Prop}
  {m : Fin n → Fin n} {Y : Drive F}
  {Q : H → Tagged F (Fin n) (Fin p)} {l : Ledger F}

def linksAt (n : ℕ) (l : Ledger F) :=
  tab vacantPointer n (fun i => (l.2.1 i).head)

def capacity (Y : Drive F) := 2*Y.1.1.1.2+1

theorem capacity_eq (j : EndGraph R (litData Y) g m) :
    capacity Y = massOf (small n Y.1.1.1.2) := by
  rw [massOf,small_card (show Y.1.1.1.2 ≤ n from j.view.bound)]
  rfl

theorem role_rows (x : Data F) :
    marked (base x) = small x.1.1 x.1.2 := by
  ext i
  rw [marked,mem_filter]
  rw [role (x:=x) i]
  simp [Hubs.side]
  rfl

set_option maxHeartbeats 950000 in
theorem registered_top (d : DirectoryAt R Y g Q l) (j : EndGraph R (litData Y) g m)
    (sl : sparse R (litData Y)) (inj : Function.Injective R.tip) (nam : p ≤ n)
    (lim : n ≤ 4*(capacity Y+p+1)) :
    ∃ z : Region, z.m = capacity Y ∧ n+1 ≤ z.N ∧ z.N ≤ 12*(n+1) ∧
      Branches.{1} (base (recount n (litData Y))) (litData Y).2.2.1
        (reg p (capacity Y) Y (linksAt n l) l.2.2) z R (others R g)
        (evalAt n Y.1.2) (Front.paint n Y) Q := by
  obtain ⟨Z,q,h⟩ := d.valid
  have e := capacity_eq j
  have v := j.view.length
  rw [e] at lim
  refine ⟨q.region none,(q.mass _).trans e.symm,(q.scale _).1,(q.scale _).2,?_⟩
  subst n
  refine Entries.top (r:=reg p (capacity Y) Y (linksAt (litData Y).1.1 l) l.2.2)
    (o:=base (litData Y)) h rfl (ready j sl inj) (role_rows (litData Y)) e nam lim
    paint_odd (fun j _ => d.star j) (fun k _ => ?_) (fun a => (lt_irrefl _ a.1))
  exact tab_in vacantPointer (fun i => (l.2.1 i).head) (R.hub k).isLt

theorem linksAt_cost (v : I → ℕ × Ledger F)
    (b : Budget T) (n : ∀ i, ((v i).1:ℝ) ≤ T i) :
    Paid F v (fun i => linksAt (v i).1 (v i).2) T := by
  have a := Fixed.var (F:=F) (X:=ℕ × Ledger F)
  have y := Fixed.var (F:=F) (X:=(ℕ × Ledger F) × ℕ)
  exact a.fst.payTab Bind.fix_ptr (y.fst.snd.snd.fst.get y.snd).fst.snd v b n

end NR53.Packing
