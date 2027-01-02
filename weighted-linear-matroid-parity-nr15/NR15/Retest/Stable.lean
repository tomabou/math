import NR15.Retest.Record

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sponsor

open NR53 NR15.Run NR15.WP NR15.WP.Union Finset
variable {F X Y Z : Type} [Field F] [DecidableEq F]
  {n h i j k m l t u v r s : ℕ} {S H U V : Finset ℕ} {x : X}
  {w p q d f g : Mem ℕ} {e : ℕ → ℕ → ℕ} {a : Mem Bool}
  {b c : Pin}
variable {D : SetUp S H w e n h t a} {C : Cache S H w e n h t p b}
variable {lo hi M : ℕ} {O : Finset ℕ}
variable {R : Probe F X}
variable {o L K J : Mem ℕ} {hit : ℕ → ℕ → Bool} {Y₀ : Type} {y : Y}
  {z : Z} {B : Mem Bool}

def look (e : ℕ → ℕ → ℕ) (hit : ℕ → ℕ → Bool) (L : Mem ℕ) (i k : ℕ) :=
  if e i k = i then hit i k else decide (1 < L (e i k))

def rest (S : Finset ℕ) (L : Mem ℕ) := S.filter fun i => L i = 0
def pale (S : Finset ℕ) (L : Mem ℕ) := S.filter fun i => L i ≤ 1
def Good (S : Finset ℕ) (o L : Mem ℕ) := ∀ i ∈ S, L i ≠ 0 → L i = o i+1
def Exhaust (S : Finset ℕ) (w : Mem ℕ) (t : ℕ) (p L : Mem ℕ) :=
  ∀ i ∈ S, t*w i ≤ p i → L i ≠ 0
def Read (S : Finset ℕ) (w : Mem ℕ) (e : ℕ → ℕ → ℕ) (hit : ℕ → ℕ → Bool)
    (t : ℕ) (p L : Mem ℕ) :=
  ∀ i ∈ pale S L, ∀ k < want w t p i, look e hit L i k = false

theorem Good.exact (G : Good S o L) (D : DAG S H w e) (v : i ∈ S)
    (u : k < w i) (l : e i k ≠ i → L (e i k) ≠ 0) :
    look e hit L i k = sees e hit o i k := by
  unfold look sees;split
  · rfl
  next m => rw [G _ (D.step _ v k u m).1 (l m)];simp

theorem Good.sound (G : Good S o L) (D : DAG S H w e) (v : i ∈ S)
    (u : k < w i) (l : look e hit L i k = true) : sees e hit o i k = true := by
  refine (G.exact D v u (fun j => ?_)).symm.trans l
  rw [look,ite_eq_right j,decide_eq_true_eq] at l
  omega

theorem Trail.known (D : DAG S H w e) (r : Trail S w e t p) (x₀ : Exhaust S w t p L)
    (G : Good S o L) (v : i ∈ S) (u : k < w i) (b : k < top t p i) :
    look e hit L i k = sees e hit o i k :=
  G.exact D v u (fun z => x₀ _ (D.step _ v k u z).1 (r i v k b z))

theorem Read.future (D : DAG S H w e) (r : Trail S w e t p) (x₀ : Exhaust S w t p L)
    (G : Good S o L) (g : Results S w e hit o) (z : Read S w e hit t p L) :
    Future S w e t p (real w o) (rest S L) (pale S L) := by
  constructor
  · intro i v
    obtain ⟨u,m⟩ := mem_filter.mp v
    exact lt_of_not_ge fun l => x₀ _ u l m
  · intro i v
    obtain ⟨u,m⟩ := mem_filter.mp v
    exact mem_filter.mpr ⟨u,by omega⟩
  · intro i v
    have u := (mem_filter.mp v).1
    have l : want w t p i ≤ w i := min_le_left ..
    by_contra! h₁
    rw [real] at h₁
    split at h₁
    · omega
    next m =>
      obtain ⟨k,h₀⟩ := Nat.exists_eq_succ_of_ne_zero m
      have y : k < top t p i := by
        have : want w t p i ≤ top t p i+1 := min_le_right ..
        omega
      exact Bool.false_ne_true ((z _ v k (by omega)).symm.trans
        ((r.known D x₀ G u (by omega) y).trans (g.yes _ u k h₀)))
  intro i v k l n
  have f := z _ v _ l
  rw [look,ite_eq_right n] at f
  exact mem_filter.mpr ⟨(D.step _ (mem_filter.mp v).1 _ (l.trans_le (min_le_left ..)) n).1,
    le_of_not_gt (of_decide_eq_false f)⟩


end NR15.Sponsor
