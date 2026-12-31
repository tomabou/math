import NR53.DualSelectCounts

/-! Inverse rank access recovers an original axis number from its ordinal in the combined order. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree.Log
open Finset

section
variable {H n j a u k r c b : ℕ} {S U : Finset ℕ}
  {A B E K : Finset (Fin n)} {x y i : Fin n} {ρ τ : Fin n → ℕ} {σ : Fin n → Bool}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
variable {t t' : Book} {d₀ : Edit} {q : Anchor} {bit : Bool}
open PriorityTree
variable {M : Board} {N T a₀ b₀ : ℕ} {b₁ : Bool} {K₁ : Finset (Fin n)}
open Phys.Uncut.Timeline.Track (pointAt point_mem)
variable {h₀ i₀ j₀ : X → ℕ} {t₀ : X → Book}

def ordinal (A : Finset (Fin n)) (ρ : Fin n → ℕ) (i : Fin n) :=
  #(A.filter fun z => ρ z < ρ i)

def atRank (H : ℕ) (t : Book) (j : ℕ) :=
  t.2.2 (handleAt H t.1.1.1 (combined t) j)

theorem Shows.prior_ordinal (d : Shows H S t σ A ρ) (a : i ∈ A) :
    priorCount H t (address t i.val) = ordinal A ρ i :=
  d.prior_count (d.cut_here a)

theorem Shows.ordinal_key (d : Shows H S t σ A ρ) (a : i ∈ A) :
    before (A.image (key t)) (key t i) = ordinal A ρ i := by
  rw [before,filter_image,card_image_of_injOn (d.distinct.mono (filter_subset ..))]
  exact congrArg card (filter_congr fun z r => d.order z r i a)

theorem Shows.inverse (d : Shows H S t σ A ρ) (a : i ∈ A) :
    ordinal A ρ i < #A ∧ atRank H t (ordinal A ρ i) = i.val := by
  let W := A.image (key t)
  have e : key t i ∈ W := mem_image_of_mem _ a
  have b : ordinal A ρ i < #W := by rw [← d.ordinal_key a];exact before_lt e
  have l : ordinal A ρ i < #(block W H 0) := by rw [d.combined_top];exact b
  refine ⟨b.trans_le card_image_le,?_⟩
  rw [atRank,handleAt,d.combined_counts.select le_rfl l,d.combined_top]
  have c : pointAt W 0 (ordinal A ρ i) = key t i :=
    before_unique (point_mem 0 b) e ((before_at 0 b).trans (d.ordinal_key a).symm)
  rw [c]
  exact (congrArg t.2.2 (d.view.file.links.forward _ (d.valid _ a)).2).trans (d.name i a)

end

/-! Descend in one pass. The combined node count is computed with two separate board reads, never with a bulk addition. -/
section
variable {H h n j a u k r c b : ℕ} {S U : Finset ℕ}
  {A B E K : Finset (Fin n)} {x y i : Fin n} {ρ τ : Fin n → ℕ} {σ : Fin n → Bool}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
variable {t t' : Book} {d₀ : Edit} {q : Anchor} {bit : Bool}
open PriorityTree
variable {M : Board} {N T a₀ b₀ : ℕ} {b₁ : Bool} {K₁ : Finset (Fin n)}
open Phys.Uncut.Timeline.Track (pointAt point_mem)
variable {h₀ i₀ j₀ : X → ℕ} {t₀ : X → Book}

theorem paid_combined (h : Fixed F h₀) (t : Fixed F t₀) (a : Fixed F j₀) (x : I → X) :
    Paid F x (fun i => selectAt (combined (t₀ (x i))) (h₀ (x i)) 0 (j₀ (x i)))
      (fun i => (access (h₀ (x i)):ℝ)) := by
  have v := Fixed.var (F:=F) (X:=(X × ℕ) × Node)
  have w := v.snd.fst.dec (.num 1)
  have i := (Fixed.num 2).times v.snd.snd.fst
  have s := fixed_total (v.fst.fst.seq t) w i
  have j := v.snd.snd.snd
  have g := Fixed.by_test (j.lt s) (w.pair (i.pair j))
    (w.pair ((i.inc (.num 1)).pair (j.dec s)))
  have l (i : I) : (h₀ (x i):ℝ) ≤ (access (h₀ (x i)):ℝ) :=
    Nat.cast_le.mpr (Nat.le_add_right ..)
  exact (track_fixed (e₀:=x) (fun x _ => down (combined (t₀ x)))
    (access_budget _) (h.pair ((Fixed.num 0).pair a)) h l g).snd.fst

theorem paid_atRank (h : Fixed F h₀) (t : Fixed F t₀) (a : Fixed F j₀) (x : I → X) :
    Paid F x (fun i => atRank (h₀ (x i)) (t₀ (x i)) (j₀ (x i)))
      (fun i => (access (h₀ (x i)):ℝ)) := by
  have w := paid_combined h t a x
  have v := Fixed.var (F:=F) (X:=X × ℕ)
  have z := v.fst.seq t
  exact (Paid.input.pair w).thenFixed
    (z.snd.snd.get (z.fst.fst.fst.snd.snd.get v.snd)) (access_budget _)

end

end NR53.OrderTree.Log
