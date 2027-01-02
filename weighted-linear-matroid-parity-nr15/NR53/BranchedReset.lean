import NR53.BranchedState
import NR53.BranchedCap

/-! Feasible motion on an existing collection of positive parts. At the end, the ordinary graph recognizes exactly the attainable tight sets of remaining units. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool} {b : Mem ℕ}

section

def run (z : Depot F) (M : ℕ) := conclude (start z M)

def terminal (z : Depot F) (M : ℕ) := litData (run z M).1.1

def Result (A : Mat F r p) (w : Fin p → ℤ) (J : Selection p)
    (S : Selection r) (L : Prices r h) (x : Data F) (d : Mem ℕ) : Prop :=
  ∃ (n : ℕ) (U H : Type) (_ : Fintype U) (_ : Fintype H) (D : Family F (Fin n) U)
    (R : Hubs D H), ∃ f m g, EndGraph R x f m ∧ Function.Injective R.tip ∧
    Pins (S:=S) f m g d ∧ ∀ T, T ⊆ S →
      (acceptsSet R f (axes m g T) ↔ ∃ K, Tight A w L J S K T)

namespace Chart
variable (a : Chart A w J S (Ordinary.shift L M) z R P f m g)
  (c : Feasible A w L J S)
include a c

theorem portals : Portals R (start z M) P f m := by
  refine ⟨a.stacked M,a.aux.gates,a.aux.head,a.aux.single,?_,?_⟩
  · intro i h
    exact (zero_add _).trans (a.quiet _ h)
  · intro i h v e
    obtain ⟨i,rfl⟩ := a.pins.all _ h
    obtain ⟨K,T,p,_,q⟩ := (a.tariff_eq i v).mp e
    have l := (L.nonneg S T).trans (c.lower _ _ p.2.1 p.1)
    rw [start,Ordinary.preset_target];omega

theorem result [Fintype H] : Result A w J S L (terminal z M) z.1.2 := by
  obtain ⟨V,K,v,k,N,B,o,b,h⟩ := (walk (a.stacked M)).graph (a.portals c) a.bij
  refine ⟨n,V,K,v,k,N,B,f,m,g,o,b,a.pins,fun T t => ?_⟩
  rw [← h _ (a.pins.mates T)]
  apply a.meaning.attainable a.pins _ t
  intro i
  change z.1.1.2 (m (g i)).val - (↑(2*M:ℕ):ℤ) = _
  rw [a.value]
  simp only [Ordinary.shift];omega

end Chart

theorem Ready.result (a : Ready A w J S (Ordinary.shift L M) z)
    (c : Feasible A w L J S) : Result A w J S L (terminal z M) z.1.2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,q⟩ := a
  exact q.result c

end

/-! Rearm the source for the next change. Only the isolated source rows are reset. Their prices have even parity, and each surviving ordinary row is untouched. -/
section

def zeroTips (x : Cabinet F) :=
  tab 0 x.1.1.1.1.1.1 (fun i =>
    if x.1.1.1.1.2.2.2 i = 0 then x.1.1.1.2 i else 0)

def close (x : Cabinet F) (d : Mem ℕ) : Depot F :=
  (((x.1.1.1.1,zeroTips x),d),x.2)

def moved (z : Depot F) (M : ℕ) := close (run z M) z.1.2

variable {x : Cabinet F}

theorem rearm [Fintype H] (a : Portals R x P f m) (k : Function.Injective R.tip)
    (l : Pins f m g d) (t : ∀ i ∈ protectedAxes f m, (x.2 i.val).1 = 0)
    (u : Meaning R P f m g A w J) (v : x.1.1.2.1 = -2*(M:ℤ))
    (w' : ∀ i : ↥S, evalAt n x.1.1.1.2 (m (g i)) = -(2*L.price i.val)) :
    Ready A w J S L (close x d) := by
  have h (i : Fin n) : zeroTips x i.val =
      if D.c i = 0 then x.1.1.1.2 i.val else 0 := by
    rw [zeroTips,a.stack.root.data.length,tab_in _ _ i.isLt,a.stack.root.data.input]
  have q (i : Fin n) (s : ¬f i) : zeroTips x i.val = x.1.1.1.2 i.val := by
    rw [h,a.gates.offGate _ s,ite_eq_left rfl]
  have z (i : Fin n) (s : f i) : zeroTips x i.val = 0 := by
    rw [h,ite_eq_right (a.nonzero s)]
  refine reprice (q:=zeroTips x) a.stack a.gates k a.head a.single l t u ?_ ?_ ?_ z ?_
  · intro i j b
    have r : ¬f i := fun e => b (a.gates.silent _ e _)
    have s : ¬f j := fun e => b (by rw [D.form.entry,a.gates.silent _ e _,neg_zero])
    rw [q _ r,q _ s]
    exact a.stack.root.pair i j b
  · intro i
    by_cases e : f i
    · apply tint_even (-(M:ℤ))
      rw [z _ e]
      have := a.free i e
      omega
    · rw [q _ e]
  · intro i b
    exact (q i (fun c => b (by rw [Wedge.home,a.head i c]; exact c))).symm
  · intro i
    have y := l.marked i
    have o : ¬f (m (g i)) := by
      intro e
      have p := a.head _ e
      have r := (a.single _ y).mate
      rw [r.1] at p
      exact r.2 p.symm
    rw [q _ o];exact w' i

end

end NR53.Branched
