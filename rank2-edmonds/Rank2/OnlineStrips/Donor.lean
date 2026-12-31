import Rank2.OnlineStrips.Roots

/-! Find a donor by one charged sweep through the previous root headers.
Counting uses the precomputed size of a member interval. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

namespace Rank2.OnlineStrips
open Forest Forest.Space Online UniformForest UniformForest.Queue OnlineFrame
variable {m p n a b c d w h : ℕ} {I J T : Type} {A B : Wire} {Y Z : Memory m p}
  {e : I → Line m} {q : T → Line m}

namespace Donor
variable (x : Layout Y) (z : Layout Z) (j : Ref Z)

@[macro_inline] def number (x : Layout Y) (i : Ref Y) := (x.members i).size

theorem number_eq (i : Ref Y) :
    number x i = count (Y.forest.set i.idx) := by
  rw [number,(x.members_sorted i).card]
  unfold Forest.Members count
  rw [Fintype.card_subtype]

@[macro_inline] def suitable (i : Ref Y) : Bool :=
  if zone z.physical j.root i.root then decide (number z j < 2*number x i) else false

theorem suitable_iff {f : Y.nodes → Z.nodes} (hc : Charge.Carries Y.forest Z.forest f)
    (i : Ref Y) : suitable x z j i = true ↔ majority f j.idx i.idx := by
  have ht := hc.move i.idx _ (show Y.forest.set i.idx i.root = true from
    i.ok.symm ▸ (Y.forest.tree i.idx).mem)
  have ha : zone z.physical j.root i.root = true ↔ f i.idx = j.idx := by
    rw [zone,j.part z.valid]
    exact ⟨fun h => Z.cover.unique ht h, fun h => h ▸ ht⟩
  simp [suitable,ha,number_eq,majority]

def search {X : Type} (visit : Fin m → Option X → Option X) :
    (k : ℕ) → (k ≤ m) → Run (Option X)
  | 0,_ => .step none 8
  | k+1,h =>
    let t := search visit k (by omega)
    .step (visit ⟨k,h⟩ t.val) (t.work+160)

@[macro_inline] def choose : (k : ℕ) → (k ≤ m) → Run (Option (Ref Y)) :=
  search (fun i u => if hv : x.occupied i then
    let a := x.ofRoot i hv
    if suitable x z j a then some a else u
    else u)

theorem choose_succ (k : ℕ) (h : k+1 ≤ m) :
    choose x z j (k+1) h =
    let i := (⟨k,h⟩ : Fin m)
    let t := choose x z j k (by omega)
    let v := if hv : x.occupied i then
        let a := x.ofRoot i hv
        if suitable x z j a then some a else t.val
      else t.val
    Run.step v (t.work+160) := rfl

theorem choose_fee (k : ℕ) (hk : k ≤ m) :
    (choose x z j k hk).work = 160*k+8 ∧ (choose x z j k hk).peak=0 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [choose_succ]
    have := (ih (by omega)).1
    exact ⟨by simp only [Run.step];omega,rfl⟩

def ready (k : ℕ) : Option (Ref Y) → Prop
  | none => ∀ i, i.root.val < k → suitable x z j i ≠ true
  | some i => suitable x z j i = true

theorem invariant (k : ℕ) (hk : k ≤ m) :
    ready x z j k (choose x z j k hk).val := by
  induction k with
  | zero => exact fun i h => (Nat.not_lt_zero _ h).elim
  | succ k ih =>
    let i : Fin m := ⟨k,hk⟩
    let t := choose x z j k (by omega)
    have hprev : ready x z j k t.val := ih _

    have keep (h : ∀ o : Ref Y, o.root = i → suitable x z j o ≠ true) :
        ready x z j (k+1) t.val := by
      cases ht : t.val with
      | some u => rwa [ht] at hprev
      | none =>
        rw [ht] at hprev
        intro o ho
        by_cases he : o.root = i
        · exact h o he
        have := mt Fin.ext he
        exact hprev _ (by dsimp [i] at this;omega)
    rw [choose_succ]
    simp only [Run.step]
    split
    · next hv =>
      split
      · next hh => exact hh
      next hh =>
        refine keep fun o ho => ?_
        have ha : suitable x z j o = suitable x z j (x.ofRoot i hv) := by
          rw [suitable,suitable,number_eq,number_eq,number_eq,ho]
          rw [o.same (x.ofRoot i hv) |>.mp ho]
          rfl
        exact fun h => hh (ha.symm.trans h)
    · next hv =>
      apply keep
      intro o ho
      exact fun _ => hv ((x.occupied_iff _).mpr ⟨o.idx,o.ok.symm.trans ho⟩)

theorem chosen {f : Y.nodes → Z.nodes} (hc : Charge.Carries Y.forest Z.forest f) :
    (choose x z j m le_rfl).val.map Ref.idx = donor f j.idx := by
  have hi := invariant x z j m le_rfl
  cases e : (choose x z j m le_rfl).val with
  | none =>
    rw [e] at hi
    have hh : ¬ ∃ i, majority f j.idx i := by
      rintro ⟨i,h⟩
      let o := x.ofRoot (atRoot Y i) (x.here i)
      exact hi o o.root.isLt ((suitable_iff x z j hc o).mpr (by
        rw [show o.idx = i from x.taken i]; exact h))
    rw [donor,dite_eq_right hh]
    rfl
  | some a =>
    rw [e] at hi
    exact (hc.donor_eq ((suitable_iff x z j hc a).mp hi)).symm

end Donor
end Rank2.OnlineStrips
