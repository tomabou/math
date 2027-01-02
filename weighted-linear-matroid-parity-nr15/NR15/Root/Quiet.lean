import NR15.Root.Clan

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

/-- Zero is the sentinel. All members of S are positive. -/
structure Last (S : Finset ℕ) (n i : ℕ) : Prop where
  found : i ≠ 0 → i ∈ S ∧ i < n
  later : ∀ j ∈ S, j < n → j ≤ i

structure Quiet (S : Finset ℕ) (h : ℕ) (v u : ℕ → ℕ) (d : Clan) : Prop extends
    DP.Heads S u, Family S h u d where
  pos : 0 ∉ S
  same : ∀ i ∈ S, ∀ j ∈ S, u i ≤ j → j ≤ i → v j = v i

def capacity (S : Finset ℕ) (u : ℕ → ℕ) := (leaders S u).card

theorem quiet (v : ℕ → ℕ) (c : S.card < 2^h) (m : 0 ∉ S) :
    Quiet S h v id initial :=
  ⟨DP.Heads.id _,empty_ok c,m,fun _ _ _ _ a b => congrArg _ (le_antisymm b a)⟩

variable (g : Quiet S h v u d)
include g

theorem Quiet.extend (f : Coarsens S v w) : Quiet S h w u d :=
  ⟨g.toHeads,g.toFamily,g.pos,fun i hi j hj a b => f _ hj _ hi (g.same _ hi _ hj a b)⟩

theorem Quiet.bind (m : i ∈ S) (e : Last S (u i) j) (n : j ≠ 0) (a : v i = v j) :
    Quiet S h v (absorb u (u i) (u j)) (combine h d (u i) (u j)) ∧
    capacity S (absorb u (u i) (u j)) + 1 = capacity S u := by
  obtain ⟨l,t⟩ := e.found n
  have p := Chief.leader g.toHeads m
  have q := Chief.leader g.toHeads l
  have b := (g.low _ l).trans_lt t
  refine ⟨⟨Heads.absorb' g.toHeads q b,g.toFamily.combine p q,g.pos,?_⟩,?_⟩
  · intro y hy z hz r s
    unfold absorb at r
    split at r
    next f =>
      have eq : v (u i) = v y := g.same _ hy _ p.mem f.le (f ▸ g.low _ hy)
      have eq' : v (u i) = v i := g.same _ m _ p.mem le_rfl (g.low _ m)
      rcases le_or_gt (u i) z with a'|b'
      · exact g.same _ hy _ hz (f.trans_le a') s
      exact (g.same _ l _ hz r (e.later _ hz b')).trans (a.symm.trans (eq'.symm.trans eq))
    exact g.same _ hy _ hz r s
  have w : leaders S (absorb u (u i) (u j)) = (leaders S u).erase (u i) := by
    ext k
    simp only [leaders,mem_image,mem_erase]
    constructor
    · rintro ⟨y,h,rfl⟩
      unfold absorb; split
      · exact ⟨b.ne,j,l,rfl⟩
      next r => exact ⟨r,y,h,rfl⟩
    rintro ⟨d,y,h,rfl⟩
    exact ⟨y,h,by simp [absorb,d]⟩
  rw [capacity,capacity,w,card_erase_add_one (g.self_mem m)]

theorem Quiet.pass (s : Last S n i) (f : i ≠ 0) (t : Last S (u i) j) (q : v i = p)
    (w : j = 0 ∨ v j ≠ p) :
    Last (S.filter (fun y => v y ≠ p)) n j := by
  obtain ⟨m,l⟩ := s.found f
  refine ⟨fun a => ⟨mem_filter.mpr ⟨(t.found a).1,w.resolve_left a⟩,
    ((t.found a).2.trans_le (g.low _ m)).trans l⟩,?_⟩
  intro y r h
  obtain ⟨a,b⟩ := mem_filter.mp r
  apply t.later _ a
  exact lt_of_not_ge fun z => b ((g.same _ m _ a z (s.later _ a h)).trans q)

end NR15.Root.Index
