import FastLDMI.Tier.Install.Mask

/-! # Recovering the new hub of each still folded component -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Install
open Polar Arbor Pulse Rewrite Traverse Sectional MM MM.Schur
noncomputable section
variable {V I K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k : ℕ} {r : Axis V} {e : V ≃ Fin m} {i j h : V}
  {M B J L : Matrix V V K} {P : Book V K} {U : Store V K}
  {x : Traverse.State V K} {D : Finset V} {T : Finset (Fin m)} {θ : V → V}
  {F : Stream.Jobs V K k} {v : Reform.Archive K k m} {α : Fin k}
  {z : Bin V K} {b : Bed V K} {c : V → Twig V K}

variable {S : Finset V}

def assign (r : Axis V) (m : V → V) (S D : Finset V) (i : V)
    (b : V → V) : Pulse (V → V) := do
  let j ← read m i
  let u ← bit S j
  test u (fun _ => do
    let p ← bit D i
    test p (fun _ => do
      let q ← equal r j i
      test q (fun _ => ref b) (fun _ => Pulse.put b j i)) (fun _ => ref b)) (fun _ => ref b)

def heads (r : Axis V) (m : V → V) (S D : Finset V) : Pulse (V → V) := do
  let b ← tab r ref
  roll r.indices ref b (assign r m S D)

section
omit [Fintype V]

theorem assign_val (r : Axis V) (m : V → V) (S D : Finset V) (i : V)
    (b : V → V) (h : V) :
    (assign r m S D i b).val h =
      if m i = h ∧ h ∈ S ∧ i ∈ D ∧ i ≠ h then i else b h := by
  simp only [assign,bind_val,ref_val,Pulse.read,bit,test_val,equal,Pulse.put,
    Function.update_apply,ite_apply,decide_eq_true_eq]
  by_cases n : m i = h
  · rw [n]; split_ifs <;> first | rfl | grind
  simp [n,Ne.symm n]

theorem assign_time (r : Axis V) (m : V → V) (S D : Finset V) (i : V)
    (b : V → V) : (assign r m S D i b).time ≤ 32 := by
  simp only [assign,bind_time,Pulse.read,bit,test_time,ref_time,equal,Pulse.put]
  split_ifs <;> decide

theorem heads_time (r : Axis V) (m : V → V) (S D : Finset V) :
    (heads r m S D).time ≤ 8+r.len*44 := by
  rw [heads,bind_time]
  exact (Nat.add_le_add (Nat.add_le_add_right (tab_le r (p:=@ref V) (n:=1) (fun _ => le_rfl)) _)
    (roll_le _ _ _ (p:=@ref V) (n:=1) (fun _ => le_rfl) (assign_time r m S D))).trans
      (by change 4+r.len*5+1+(3+r.len*39) ≤ _; omega)

end

theorem assigned (a : Choice x D θ) (s : x.m h = h) (i : V) :
    x.m i = h ∧ h ∈ frontier x ∧ i ∈ D ∧ i ≠ h ↔ i = θ h ∧ i ≠ h := by
  constructor
  · rintro ⟨m,v,p,t⟩
    have z := (a.hub h s ((mem_frontier ..).mp v).2 i m).mp p
    simp [pattern,mem_symmDiff,t] at z
    exact ⟨z,t⟩
  rintro ⟨rfl,g⟩
  have y : folded (x.nodes h) := by
    by_contra b
    exact g (a.keep h s b)
  have p := a.within h s
  exact ⟨p,(mem_frontier ..).mpr ⟨s,y⟩,(a.hub _ s y _ p).mpr
    (by simp [pattern,mem_symmDiff,g]),g⟩

theorem heads_val (r : Axis V) (a : Choice x D θ) (s : x.m h = h) :
    (heads r x.m (frontier x) D).val h = θ h := by
  have p (b : List V) :
      (b.foldr (fun i z => (assign r x.m (frontier x) D i z).val) id) h =
        if θ h ∈ b then θ h else h := by
    induction b with
    | nil => simp
    | cons i b ih =>
      rw [List.foldr_cons,assign_val,ih]
      simp only [assigned a s,List.mem_cons]
      split_ifs <;> grind
  rw [heads,bind_val,roll_val]
  exact (p _).trans (if_pos (r.contains _))

theorem heads_choice (r : Axis V) (a : Choice x D θ) :
    Choice x D (heads r x.m (frontier x) D).val := by
  refine ⟨fun h u => ?_,fun h u y => ?_,a.leaf,fun h u y => ?_⟩
  · rw [heads_val r a u]; exact a.within h u
  · exact (heads_val r a u).trans (a.keep h u y)
  rw [heads_val r a u]
  exact a.hub h u y

end
end FastLDMI.Tier.Install
