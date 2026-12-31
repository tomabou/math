import Rank2.Union.Batch

/-! Each relation pays ten fixed operations. Table writes amortize
against the at most 2m newly occupied slots. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m
open Flat
variable {σ : Type} {g : Gauge K} {h : ℕ} {t : Ends m} {d : Change m}

namespace Book
open Large Large.Flow Code
open Internal (Cost Low)
variable {b b' b'' : Book m σ K} {r : Clause m σ}

variable [Fintype I] [DecidableEq K] {x : I → K} {t : I → Clause m σ}

def many (t : I → Clause m σ) : List I → Page m σ →
    Flow (Stack m I) (Stack m I) (Page m σ)
  | [],a => ret a
  | i::l,a => (applyOne a (t i) i).bind (many t l)

def rules (x : I → K) (t : I → Clause m σ) (l : List I) (v : T → K) :=
  ∀ i ∈ l, ((t i).ends.eqn (x i)).Holds v

def listTags (x : I → K) (t : I → Clause m σ) (l : List I) (r : Clause m σ) (c : K) :=
  ∃ i ∈ l, r = t i ∧ c = x i

theorem many_ok (hb : b.Sound g h) (hc : ∀ i, height g (x i) ≤ h)
    (hl : ∀ i, (t i).ends.link = true ↔ x i ≠ 0) (l : List I) :
    ∃ b', b.Added b' g h (rules x t l) (listTags x t l) ∧
      Holds (many t l b.page) (height g) (x,b.file) (x,b'.file) b'.page
        (l.length*34+(58*m+2)*(b.left-b'.left)) (tax m h) := by
  induction l generalizing b with
  | nil =>
    refine ⟨b,⟨hb,le_rfl,fun _ _ h => ⟨h,rfl⟩,?_,by simp [rules]⟩,
      (ret_spec b.page _ _).weaken (Nat.zero_le _) (Nat.zero_le _)⟩
    intro i r he hu; rw [he] at hu; contradiction
  | cons i l ih =>
    obtain ⟨b₁,h₁,c₁⟩ := applyOne_ok hb x i hc (hl i)
    have e₁ := h₁.added hb (hc i) (hl i)
    obtain ⟨b₂,e₂,c₂⟩ := ih e₁.sound
    refine ⟨b₂,(e₁.chain e₂).map ?_ ?_,(c₁.bind (f:=many t l) c₂).weaken ?_ (max_le le_rfl le_rfl)⟩
    · intro v; simp [rules]
    · intro r y hy
      rcases hy with hh|⟨j,hj,hr,he⟩
      · exact ⟨i,List.mem_cons_self,hh⟩
      · exact ⟨j,List.mem_cons_of_mem _ hj,hr,he⟩
    · have eq : b.left - b₂.left = (b.left-b₁.left)+(b₁.left-b₂.left) := by
        have := e₁.le; have := e₂.le; omega
      rw [List.length_cons,eq,Nat.mul_add];omega

def all (a : Page m σ) (t : I → Clause m σ) :
    Flow (Stack m I) (File m) (Page m σ) :=
  (many t Finset.univ.toList a).bind fun y => exec .snd y

theorem all_ok (hb : b.Sound g h) (hc : ∀ i, height g (x i) ≤ h)
    (hl : ∀ i, (t i).ends.link = true ↔ x i ≠ 0) :
    ∃ b', b.Added b' g h (fun v => ∀ i, ((t i).ends.eqn (x i)).Holds v)
      (fun r c => ∃ i, r = t i ∧ c = x i) ∧
      Holds (all b.page t) (height g) (x,b.file) b'.file b'.page
        (Fintype.card I*34+(58*m+2)*(b.left-b'.left)) (tax m h) := by
  obtain ⟨b',he,ht⟩ := many_ok hb hc hl Finset.univ.toList
  have hv : Meets ((.snd : Code (Stack m I) _).run (height g) (x,b'.file)) b'.file 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  rw [Finset.length_toList,Finset.card_univ] at ht
  exact ⟨b',he.map (by simp [rules]) (by simp [listTags]),
    (ht.bind (f:=fun y => exec .snd y) (exec_spec hv _)).weaken (by omega) (by omega)⟩
end Book
end Rank2.Local
