import GMP.Time.Search.Promote

/-!
# Seeding the active lists

The root order is consumed twice, once for the origin and label table
and once for the active list at level zero. The original list is
available also for initializing the two discovery devices.
-/

namespace GMP.Search.Change

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

abbrev First := Roll.Data × Tags.Table × Timeline.Table

namespace First

def start (z : Roll.Data × ℕ) : Run First :=
  Cost.bind (Cost.frame Tags.start (z.2,z)) fun a =>
  Cost.bind (Cost.frame Timeline.allocate (a.2,a.1)) fun b =>
  Cost.bind (Cost.frame Roll.register (b.1.2,b.1.1,b.2)) fun u =>
  ret (u.2.1,u.1,u.2.2)

theorem start_checked : Checked Bit start := by
  certify_cost [Tags.start_checked,Timeline.allocate_checked,Roll.register_checked]

variable {n m : ℕ} {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}

theorem init_push (c : Config (Node n m)) :
    (VL.init []).push (c.roots.filter Tags.active) Tags.zero = VL.init c.roots := by
  unfold VL.push VL.init
  congr 1
  funext p
  by_cases h : p = 0
  · subst p
    simp [Tags.active,Tags.zero]
  have h' := Ne.symm h
  simp [Tags.active,Tags.zero,h,h']

theorem length (A : UMP.PairMatrix Bit n m) (s : UMP.Selection m) :
    (config A s).roots.length ≤ n := by
  simp only [config,Reverse.setup,List.length_map]
  exact (List.length_filter_le ..).trans_eq List.length_finRange

theorem cost (N : ℕ) : (Timeline.allocate N).2 = 5 + 6*N := by rw [Timeline.allocate_eq]

theorem amount (N : ℕ) : Timeline.amount (Timeline.allocate N).1 = 0 := by
  rw [Timeline.allocate_eq]
  exact Arena.empty_potential _

theorem start_spec (A : UMP.PairMatrix Bit n m) (s : UMP.Selection m) :
    let c := config A s
    let N := Tree.capacity n m
    let u := start (Tags.roots c,N)
    u.1.1 = Tags.roots c ∧ Tags.Stores u.1.2.1 c (initial A s) ∧
      Timeline.Stores u.1.2.2 (initial A s).vl ∧
      u.2 + Timeline.amount u.1.2.2 ≤ 19 + 9*N + 89*n := by
  let c := config A s
  let N := Tree.capacity n m
  have small (x : Node n m) (_ : x ∈ c.roots) : Tags.zero x < N :=
    (Names.positive x).trans (Names.bound x)
  have fresh (x : Node n m) (_ : x ∈ c.roots) (p : ℕ) :
      x ∉ (VL.init []).bucket p := by simp [VL.init]
  obtain ⟨tr,tags,one⟩ := Tags.start_spec c (Reverse.chartAt A s (2*m+n))
  obtain ⟨rt,slots,two⟩ :=
    Roll.register_spec (Timeline.stores_empty n m) small fresh (roots_once A s)
      (rfl : Tags.roots c = Roll.encode Tags.zero Tags.active c.roots)
  rw [init_push] at slots
  rw [amount] at two
  have hn : c.roots.length ≤ n := length A s
  simp only [c] at tr tags one rt slots two hn
  simp only [start,Cost.bind,Cost.frame,ret,tr,rt,cost]
  exact ⟨trivial,tags,slots,by omega⟩

end First
end GMP.Search.Change
