import NR15.Flag.MatchingTicket
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lax
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold
open NR15.Height NR15.Tier.Track Finset Classical
variable {F I : Type} [Field F] {κ : Archive F I} {k : ℕ}
  {a b d : Slip F I} {xs ys zs : List (Slip F I)} {S : Set I}
  {u v : ℕ → Option ℤ} {g : I → Option ℤ → Prop}
  {q : Option ℤ} {m l : ℤ} {i : I}

def ahead (κ : Archive F I) (u : ℕ → Option ℤ) (k : ℕ) (i : I) (q : Option ℤ) :=
  ∃ j, After κ i k j ∧ q = u j

def add (g : I → Option ℤ → Prop) (q : Option ℤ) (a : Slip F I) :
    I → Option ℤ → Prop :=
  fun i t => if i ∈ a.domain then t = q else g i t

def paid (g : I → Option ℤ → Prop) (q : Option ℤ) (a : Slip F I) :=
  q = none ∨ ∃ i ∈ a.domain, g i (lower q a.width)

def charge (g : I → Option ℤ → Prop) (q : Option ℤ) (a : Slip F I) :=
  meet q a.bottom a.width - if paid g q a then 0 else 4

def chosen (S : Set I) (q : Option ℤ) (a : Slip F I) :=
  q ≠ none → ∃ i ∈ S, i ∈ a.domain

inductive Counts (S : Set I) : List (Slip F I) → (I → Option ℤ → Prop) → ℤ → Prop
  | nil {g : I → Option ℤ → Prop} : Counts S [] g 0
  | cons {a : Slip F I} {xs : List (Slip F I)} {q : Option ℤ} {g : I → Option ℤ → Prop} {m : ℤ} (c : chosen S q a) (e : Counts S xs (add g q a) m) :
      Counts S (a::xs) g (m + charge g q a)

theorem ahead_end (κ : Archive F I) (u : ℕ → Option ℤ) :
    ahead κ u κ.count = fun _ _ => False := by
  funext i q
  apply propext
  refine iff_false_intro ?_
  rintro ⟨j,⟨h,r,_⟩,_⟩
  exact r.not_ge h

theorem ahead_eq (κ : Archive F I) (h : ∀ j ≥ k, u j = v j) :
    ahead κ u k = ahead κ v k := by
  funext i q
  apply propext
  apply exists_congr
  intro j
  exact and_congr_right fun e => by rw [h j e.1]

theorem advance (p : Has κ k a) :
    ahead κ u k = add (ahead κ u (k+1)) (u k) a := by
  funext i q
  apply propext
  unfold add
  split
  · next h =>
    have y := (p.area i).mpr h
    constructor
    · rintro ⟨j,⟨l,r,t,x⟩,b⟩
      have : k = j := le_antisymm l (le_of_not_gt (fun m => x k le_rfl m y))
      rwa [this]
    exact fun v => ⟨k,⟨le_rfl,p.valid,y,by intros; omega⟩,v⟩
  next h =>
  apply exists_congr
  intro j
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨m,l,t,x⟩
    have z : k ≠ j := by rintro rfl;exact h ((p.area _).mp t)
    exact ⟨by omega,l,t,fun i h => x i (by omega)⟩
  rintro ⟨m,l,t,x⟩
  refine ⟨by omega,l,t,?_⟩
  intro s e r
  rcases e.eq_or_lt with rfl|e
  · exact fun t => h ((p.area _).mp t)
  exact x _ e r

theorem charged (p : Has κ k a) :
    Height.tally κ u k = charge (ahead κ u (k+1)) (u k) a := by
  have w : linked κ u k ↔ paid (ahead κ u (k+1)) (u k) a := by
    unfold linked paid
    refine or_congr Iff.rfl ?_
    rw [lengthAt,p.time]
    constructor
    · rintro ⟨j,⟨i,h,r⟩,e⟩
      exact ⟨i,(p.area i).mp h,j,r,e⟩
    rintro ⟨i,h,j,r,e⟩
    exact ⟨j,⟨i,(p.area i).mpr h,r⟩,e⟩
  simp only [Height.tally,charge,beginAt,lengthAt,p.base,p.time,w]

theorem count_from (p : Read κ 0 xs) (r : Touches κ u S) :
    Counts S xs (ahead κ u xs.length) (∑ k ∈ range xs.length, Height.tally κ u k) := by
  induction xs with
  | nil => rw [List.length_nil,range_zero,sum_empty];exact .nil
  | cons a xs ih =>
    rw [Read,Nat.zero_add] at p
    rw [List.length_cons,sum_range_succ,charged p.1]
    have b := ih p.2
    rw [advance p.1] at b
    refine .cons ?_ b
    intro w
    obtain ⟨i,t,z⟩ := r _ p.1.valid w
    exact ⟨i,t,(p.1.area _).mp z⟩

end NR15.Flag.Lax
