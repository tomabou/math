import FastLDMI.Window.Cache.All

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

def bornNow (s t : State V K) (i : V) : ℕ :=
  if 0 < t.stamp i ∧ s.stamp i = 0 then 1 else 0

theorem size_eq (s : State V K) :
    size s = ∑ i, if 0 < s.stamp i then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp [size]

theorem Persists.more (v : Persists s t) :
    (∑ i, bornNow s t i) + size s = size t := by
  rw [size_eq,size_eq,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases x : 0 < s.stamp i
  · simp [bornNow,x,v.grow x,x.ne']
  simp [bornNow,not_lt.mp x |>.antisymm (Nat.zero_le _)]

theorem claim_bound (x : Registry D s g w) (v : s.Valid M) (u : t.Closed M)
    (b : Persists s t) (h : V) :
    claim D s w h ≤ ∑ i ∈ family D.hub h, bornNow s t i := by
  unfold claim
  split
  · rename_i z
    cases r : (w h).hit with
    | none => exact Nat.zero_le _
    | some y =>
      obtain ⟨j,a⟩ := y
      by_cases y : j = h
      · subst j; simp
      simp only [if_neg y]
      obtain ⟨m,k,e⟩ := x.choose v z.1 z.2 r
      have p : t.active j := by
        have w := v.book.exists_at k.2
        have n : t.row D (s.first j) j ≠ 0 := by
          have g : t.row D (s.first j) = s.row D (s.first j) := by
            cases r : s.first j
            · rfl
            rw [r] at w
            simp only [State.row,b.vector _ w]
          rw [g]; exact v.book.contact k.2
        exact fun d => n (u.off d (b.known w).1)
      have q := u.valid.star_tag (m.trans z.1.symm)
      have hit : t.free D h ∨ t.free D j := by
        cases g : t.mode j with
        | off => exact (p g).elim
        | pin => exact .inl (.inl ⟨(State.has_tag q).1.symm.trans g,z.1⟩)
        | full =>
          by_cases e : t.tag j = j
          · exact .inl (.inr ⟨(State.has_tag q).1.symm.trans g,by rw [← q,e];exact y⟩)
          exact .inr (.inr ⟨g,e⟩)
      have a (i : V) (q : D.hub i = h) (z : s.mode i = .off) (n : t.free D i) :
          1 ≤ ∑ l ∈ family D.hub h, bornNow s t l := by
        have g : s.stamp i = 0 := Nat.eq_zero_of_not_pos fun k => (v.eligible k).active z
        have l : bornNow s t i = 1 := by simp [bornNow,u.ready n,g]
        rw [← l]; exact single_le_sum (fun _ _ => Nat.zero_le _) (family_mem.mpr q)
      exact hit.elim (a _ z.1 z.2) (a _ m k.1)
  exact Nat.zero_le _

theorem claim_all (x : Registry D s g w) (v : s.Valid M) (u : t.Closed M)
    (b : Persists s t) :
    ∑ h, claim D s w h ≤ size t-size s := by
  have z := Finset.sum_le_sum (s := univ) (fun i _ => claim_bound x v u b i)
  rw [show (∑ i, ∑ j ∈ family D.hub i, bornNow s t j) = ∑ j,bornNow s t j from
    Finset.sum_fiberwise univ D.hub _] at z
  have a := b.more
  omega

end
end FastLDMI.Gliding
