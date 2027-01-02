import NR15.Tier.EfCircuit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Book.Double
open Finset Substitute Substitute.Pool NR53.Recovery.Labels Mid Force
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {s : ℝ}
  {a : Argument F} {z : Region} {u : ℕ}

open Pins
variable {w : Directory F J} {i : J} {V : Type} [Fintype V] [DecidableEq V]

variable (h : ∀ i, Budgeted (w.arg i) (w.zone i) (w.ref i))
  (g : ∀ i, Circuit w i)

def runner (e : 2 < s) : Upper.Network (active w e) (ledger w s) (spec w) where
  layer i := (g i).descent e (h i)
  leaf _ := rfl

include h g in
theorem dimensions (i : J) :
    ∃ H, Deck.Geometry (shortPage (w.arg i)) (w.zone i).a (w.zone i).c (w.zone i).d (w.zone i).N H := by
  obtain ⟨y,t⟩ := (h i).quota
  exact ⟨y,t.geometry (r:=NR15.Strip.fast (heavy (w.arg i))) (b:=testRow (w.arg i))
    (g i).job.toSites.distinct⟩

include h g in
theorem allocated (e : 2 < s) : Upper.Allocated (active w e) (ledger w s) s := by
  let v := runner h g e
  have D (i : J) := (dimensions h g i).choose_spec
  have E (i : J) : (shortPage (w.arg i)).n false = (shortPage (w.arg i)).n true :=
    (v.ready i).dim
  refine ⟨prepare w s (fun i => max 0 ((shortPage (w.arg i)).n true - 1)) h,
    paid_tip (Subtype.val : Terminal F → Argument F),
    fun _ => le_add_of_nonneg_left (Nat.cast_nonneg _),
    ⟨branch,Fixed.var.fst.snd.fst.fst,fun i => (h i).active,Subtype.property⟩,
    ?_,?_,?_,?_,?_,?_,?_,fun i => (h i).mass⟩
  · intro i
    exact Mid.slender (w.zone i).shape ((D i).sides (g i).job.toSites.distinct (E i))
  · intro i
    change count (w.arg i) ≤ 64*(w.zone i).N
    have y := (h i).labels
    omega
  · intro i
    change (shortPage (w.arg i)).1 ≤ 64*(w.zone i).N+2
    have y := (D i).count
    omega
  · intro i
    change size (w.arg i) ≤ 64*(w.zone i).N
    have y := (h i).quota.choose_spec.bound
    omega
  · intro i
    exact (w.zone i).inner (D i).small
  · intro i
    change (shortPage (w.arg i)).n true ≤ max 0 ((shortPage (w.arg i)).n true - 1) + 1
    omega
  intro i
  have a := (h i).links.disjoint (r:=NR15.Strip.fast (heavy (w.arg i))) (b:=testRow (w.arg i))
    (g i).job.toSites.distinct
  exact allocation (D:=shortPage (w.arg i)) e (by have := (D i).small;have := E i;omega) a

def bill (s : ℝ) (z : Region) (m : ℕ) (y : Return F) :=
  balance s z + Upper.stake s (64*z.N) (Pool.chosen m y.2.2).card

include h g in
theorem charged {δ : ℝ} (d : 0 < δ) :
    ∃ (p : Code F (Argument F) (Return F)) (C : ℕ), ∀ i,
      w.claim i (p.run (w.raw i)).1 ∧
      ((p.run (w.raw i)).2:ℝ) ≤ C * bill (9/4+δ) (w.zone i) (count (w.raw i))
        (p.run (w.raw i)).1 := by
  have a : 2 < 9/4+δ := by linarith
  let v := runner h g a
  obtain ⟨p,C,b⟩ := v.light_execute a (allocated h g a) (square_product F δ d) Book.empty
  refine ⟨p,C,fun i => ?_⟩
  erw [(b i).1]
  exact ⟨v.claim i,(b i).2⟩

end NR53.Recovery.Book.Double

