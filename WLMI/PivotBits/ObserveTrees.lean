import WLMI.PivotBits.Affine
import WLMI.Arrays.RibbonRangeCost

/-!
# Masked sum trees on arbitrary search histories

Each stored strand is a load of leaves which are either zero or elements
of the available scalar pool. We do not need the two index functions to
be mutual inverses, or the active set to agree with the actual support.
-/
noncomputable section
namespace WLMI.PivotBits.Trees
open WLMI.Ribbon WLMI.LV WLMI.Ordering WLMI.Delay WLMI.Height Finset
variable {K : Type} [Field K] [DecidableEq K] {n h l d a b : ℕ}
    {S C : K → Prop} {T : Forest K n h} {X : Index T d l} {g : Gauge K}

omit [DecidableEq K] in
/-- Older leaves can come from different occasions with different
denominators. Use the product of the denominators as a witness. -/
theorem union {ι : Type*} {F : ι → K → Prop} (s : Finset ι)
    (h : ∀ i ∈ s, Joint g (F i) b) :
    Joint g (fun x => ∃ i ∈ s, F i x) (s.card*(b+g.loss)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,one_ne_zero,g.mono (Nat.zero_le _) g.one,?_⟩
    rintro _ ⟨i,hi,_⟩
    exact (notMem_empty i hi).elim
  | @insert i s hi ih =>
    have hp := ih (fun j hj => h j (mem_insert_of_mem hj))
    have ha := hp.both (h i (mem_insert_self ..))
    rw [card_insert_of_notMem hi,Nat.succ_mul,← Nat.add_assoc]
    apply ha.sub
    rintro x ⟨j,hj,hx⟩
    rcases mem_insert.mp hj with rfl|hs
    · exact .inr hx
    · exact .inl ⟨_,hs,hx⟩

def Leaves (S : K → Prop) (T : Forest K n h) (X : Index T d l) : Prop :=
  ∀ j t, ∃ v, X j t = T.load v ∧ ∀ i, v i = 0 ∨ S (v i)

theorem load (S : K → Prop) (T : Forest K n h) (w : Bits n l) (p : Perm n)
    {M : Tab K d n} (hm : ∀ j i, S (M j i)) :
    Leaves S T (Ribbon.load T w p M) := by
  intro j t
  refine ⟨_,rfl,?_⟩
  intro i
  split
  · exact .inr (hm _ _)
  · exact .inl rfl

theorem Leaves.plant (hx : Leaves S T X) (w : Bits n l) (p : Perm n) (j : Fin d)
    {v : Vec K n} (hv : ∀ i, S (v i)) : Leaves S T (Ribbon.plant T w p X j v) := by
  intro k t
  unfold Ribbon.plant
  by_cases he : k = j
  · subst k
    rw [Function.update_self]
    exact load S T w p (M:=fun _ : Fin d => v) (fun _ => hv) j t
  · rw [Function.update_of_ne he]
    exact hx k t

theorem Leaves.erase (hx : Leaves S T X) (p : Perm n) (i : Fin n) :
    Leaves S T (Ribbon.erase T p X i) := by
  intro j t
  obtain ⟨v,he,hv⟩ := hx j t
  rw [Ribbon.erase,he,T.write]
  refine ⟨_,rfl,?_⟩
  intro k
  by_cases h : k = p.2 i
  · exact .inl (by rw [h,Function.update_self])
  · rw [Function.update_of_ne h]; exact hv k

theorem Leaves.peek (hx : Leaves S T X) (j : Fin d) (t : Fin l) (i : Fin n) :
    Gate S C n (T.get (X j t) i) := by
  obtain ⟨v,he,hv⟩ := hx j t
  rw [he,T.read,SumTree.partialSum]
  have h (u : Fin n) (_ : u ∈ univ) : Gate S C 0 (if u ≤ i then v u else 0) := by
    split
    · rcases hv u with h|h
      · rw [h]; exact .zero
      · exact .read h
    · exact .zero
  simpa only [card_univ,Fintype.card_fin,zero_add] using Gate.sum univ h

def Partial (T : Forest K n h) (X : Index T d l) (q : Vec K d) (x : K) :=
  ∃ i t, ∃ s : Finset (Fin d), x = ∑ j ∈ s, q j * T.get (X j t) i

theorem partial_height (hx : Leaves S T X) {q : Vec K d} (hq : ∀ j, C (q j))
    (hs : Joint g S a) (hc : Joint g C b) :
    Joint g (Partial T X q) (a+(n+1+d)*(b+g.loss+1)) := by
  apply hs.advance hc
  rintro _ ⟨i,t,s,rfl⟩
  exact (Gate.sum s (fun j _ => (hx.peek j t i).mul (hq j))).mono
    (Nat.add_le_add_left (by simpa only [Fintype.card_fin] using card_le_univ s) _)

theorem included (T : Forest K n h) (X : Index T d l) (q : Vec K d) (i t) :
    Partial T X q (Ribbon.digest T X q i t) := ⟨i,t,univ,rfl⟩

end WLMI.PivotBits.Trees
