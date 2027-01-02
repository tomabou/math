import NR15.Root.Density
import NR15.Run.Compile

/-! Weighted cancellation. The signs in the proof count sample
weights, never field elements. A claimed common ratio is forced
whenever the sampled column mass is more than twice the budget. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS
open NR53 Finset
variable {F I : Type} [Field F] [DecidableEq F]
  {w : I → ℕ} {a : ℕ} {q : F} {u : I → F} {S T : Finset I}

def vote (x y : F × ℕ) : F × ℕ :=
  if x.1 = y.1 then (x.1,x.2+y.2)
  else if y.2 ≤ x.2 then (x.1,x.2-y.2) else (y.1,y.2-x.2)

def bias (q : F) (x : F × ℕ) : ℤ := if x.1 = q then x.2 else -(x.2:ℤ)

theorem domination (q : F) (x y : F × ℕ) :
    bias q x + bias q y ≤ bias q (vote x y) := by
  unfold bias vote
  split_ifs <;> grind

theorem vote_fixed : Fixed F (fun z : (F × ℕ) × (F × ℕ) => vote z.1 z.2) := by circuit

def tally (w : I → ℕ) (u : I → F) (l : List I) :=
  l.foldl (fun x i => vote x (u i,w i)) (0,0)

theorem positive (w : I → ℕ) (u : I → F) (l : List I) (q : F) :
    (l.map (fun i => bias q (u i,w i))).sum ≤ bias q (tally w u l) := by
  induction l using List.reverseRecOn with
  | nil => simp [tally,bias]
  | append_singleton l i ih =>
    rw [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    have h := domination q (tally w u l) (u i,w i)
    simpa [tally] using (add_le_add ih le_rfl).trans h

variable [DecidableEq I] [Fintype I]

theorem consensus {l : List I} (d : l.Nodup) (s : mass w S ≤ a)
    (b : 2*a < mass w l.toFinset) (r : ∀ x ∈ l, x ∉ S → u x = q) :
    (tally w u l).1 = q := by
  let D (i : I) := bias q (u i,w i)
  have e : (∑ i ∈ l.toFinset \ S, D i) = mass w (l.toFinset \ S) := by
    simp only [mass,Nat.cast_sum]
    apply sum_congr rfl
    intro i m
    rcases mem_sdiff.mp m with ⟨h,n⟩
    simp [D,bias,r i (List.mem_toFinset.mp h) n]
  have t : -(mass w (l.toFinset ∩ S):ℤ) ≤ ∑ i ∈ l.toFinset ∩ S, D i := by
    simp only [mass,Nat.cast_sum,← sum_neg_distrib]
    exact sum_le_sum fun i _ => by simp only [D,bias]; split <;> omega
  have u₁ := positive w u l q
  rw [← List.sum_toFinset D d,← part D S _, e] at u₁
  have u₂ := outside s b
  have u₃ := (mono (inter_subset_right : l.toFinset ∩ S ⊆ S)).trans s
  by_contra h
  rw [bias,ite_eq_right h] at u₁
  omega

open NR15.Root.Path

theorem consensus_ratio {K : Matrix I I F} {i j : I} {l : List I}
    (d : l.Nodup) (s : mass w S ≤ a) (b : 2*a < mass w l.toFinset)
    (h : l.toFinset ⊆ hits K i) (rank : RankOne K S Sᶜ)
    (hi : i ∈ S) (hj : j ∈ S) (ex : Exposed K S j) :
    let q := (tally w (fun x => K x j / K x i) l).1
    q ≠ 0 ∧ ∀ x ∉ S, K x j = q * K x i := by
  have g : a < deg K w i := lt_of_lt_of_le (by omega) (mono h)
  obtain ⟨c,n,e⟩ := factor rank hi hj (heavy s g)
  dsimp
  have y (x) (m : x ∈ l) (a₁ : x ∉ S) : K x j / K x i = c :=
    (div_eq_iff (mem_hits.mp (h (List.mem_toFinset.mpr m)))).mpr (e _ a₁)
  rw [consensus d s b y]
  exact ⟨n ex,e⟩

end NR15.Root.DNS
