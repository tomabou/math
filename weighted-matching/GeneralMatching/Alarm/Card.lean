import GeneralMatching.Alarm.Insert

/-!
節点の表。第一欄は根ならラベル、根でなければ空。第二欄の価格と
第三欄の補正は時刻ゼロに換算して保存する。価格を進めても表は変わらない。
-/
namespace GM.Alarm
open Finset WM Search Owner GM.Priority
noncomputable section

abbrev Card := Option Search.Label × ℝ × ℝ
abbrev Cards := Trie.T Card

def read (n : ℕ) (h : Cards) (i : ℕ) : Card := Trie.lookup n h i (none,0,0)
def label (n : ℕ) (h : Cards) (i : ℕ) := (read n h i).1.getD start
def speed (τ : ℝ) (c : Option Search.Label) := c.elim (0:ℝ) fun p =>
  if p.1.isSome then (if p.2.isSome then -τ else 0) else τ
def value (τ : ℝ) (c : Card) := c.2.1 + speed τ c.1
def offset (τ : ℝ) (c : Card) := c.2.2 + speed τ c.1
def intercept (n : ℕ) (h : Cards) (i : ℕ) := (read n h i).2.2

def description (F : Tree) (s : Paint) (y : ℕ → ℝ) (τ : ℝ) (g : ℕ → ℝ) (i : ℕ) : Card :=
  if i ∈ F.R then (some (s i),y i - stride s τ i,g i) else (none,y i,0)

structure Aligned (n : ℕ) (F : Tree) (s : Paint) (y : ℕ → ℝ) (τ : ℝ) (g : ℕ → ℝ)
    (h : Cards) : Prop where
  data : ∀ i ∈ F.I, read n h i = description F s y τ g i
  off : ∀ i < 2^n, i ∉ F.I → (read n h i).1 = none

variable {F H : Tree} {G : Network} {K : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d : ℕ} {S T : Nodes}
variable {f f' : Priority.Values} {q m q' m' : Diary} {x : Notice} {b : Sheet} {t : Atlas}
  {r : ℕ → ℕ} {o : Option Notice} {l : List ℕ} {c : Bid}
variable {h h' : Cards} {r' : ℕ → ℕ} {tags : Tags}

theorem speed_eq (s : Paint) (τ : ℝ) (i : ℕ) :
    speed τ (some (s i)) = stride s τ i := by
  rcases cases_label (s i) with a|⟨_,a⟩|⟨_,_,a⟩|⟨_,a⟩ <;>
    simp [speed,stride,Outer,Inner,a,start,out,Search.fork,waitFor]

namespace Aligned
variable (p : Aligned n F s y τ g h)
include p

theorem root (hi : i ∈ F.R) :
    read n h i = (some (s i),y i - stride s τ i,g i) :=
  (p.data i (F.roots hi)).trans (if_pos hi)

theorem absent (hi : i < 2^n) (ne : i ∉ F.R) : (read n h i).1 = none := by
  by_cases j : i ∈ F.I
  · rw [p.data _ j,description,if_neg ne]
  exact p.off i hi j

theorem color (hi : i ∈ F.R) : label n h i = s i := by rw [label,p.root hi]; rfl

theorem price (hi : i ∈ F.I) : value τ (read n h i) = y i := by
  rw [p.data _ hi,description]
  split
  · simp [value,speed_eq]
  simp [value,speed]

theorem shift (hi : i ∈ F.R) : offset τ (read n h i) = g i + stride s τ i := by
  rw [p.root hi]; simp [offset,speed_eq]

theorem advance (δ : ℝ) : Aligned n F s (Search.advance F s y δ) (τ+δ) g h := by
  refine ⟨?_,p.off⟩
  intro i hi
  rw [p.data _ hi,description,description]
  split
  · rename_i hr
    rw [advance_root hr,stride_add]
    congr 2; abel
  next hr => rw [advance_below hr]

end Aligned
end
end GM.Alarm

