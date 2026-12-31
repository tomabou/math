import Rank2.Forest.Guide
import Rank2.Online.Address
import Rank2.Forest.Evaluate

/-! A linear-size shortlist of coefficients that always identifies the
anchor for an internal obstruction. A retained tree is scanned only on
its own sites, plus its one recorded failed test. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit

structure Target (m : ℕ) (J : Type) where
  i : Fin m
  j : Fin m
  c : J
  tag : Tag

namespace Target
variable {m : ℕ} {J K : Type} [Field K] {B D W : Support m} {T : Tree B} {U : Tree W}
    {a : Left m K} {b : Right m K} {C : Mid m K} {R : Matrix (Line m) J K}
    {i j : Fin m} {c d : J} {t : Target m J}

def guide (t : Target m J) : Guide m J := ⟨t.i,t.j,only (some t.c)⟩

def fails (a : Left m K) (C : Mid m K) (R : Matrix (Line m) J K) (t : Target m J) :=
  Tag.coeff a C (actual R t.c) t.i t.j t.tag ≠ 0

def basic (U : Tree W) (c : J) : List (Target m J) :=
  (Online.ordered (Finset.univ.filter fun i => W i)).flatMap fun i =>
    [⟨i,i,c,.direct⟩,⟨U.parent i,i,c,.mixed⟩]

theorem basic_length (U : Tree W) (c : J) : (basic U c).length = 2*count W := by
  simp [basic,List.length_flatMap,count,Nat.mul_comm]

theorem basic_mem : t ∈ basic U c ↔
    ∃ i, W i = true ∧ (t = ⟨i,i,c,.direct⟩ ∨ t = ⟨U.parent i,i,c,.mixed⟩) := by
  simp [basic]

def On (B : Support m) (t : Target m J) := B t.i = true ∧ B t.j = true

theorem basic_on (h : t ∈ basic U c) : t.On W := by
  obtain ⟨i,hi,rfl|rfl⟩ := basic_mem.mp h
  · exact ⟨hi,hi⟩
  · exact ⟨U.stays i hi,hi⟩

theorem On.mono (h : t.On W) (hw : Inside W B) : t.On B :=
  ⟨hw _ h.1,hw _ h.2⟩

theorem directs (hd : Inside B D) (ht : t.On B)
    (hf : t.fails (T.predicted C b) C R) : Directs D T C b R t.guide :=
  direct_inner hd ht.1 ht.2 (Tag.small _ _ _ _ _ _ _ (by simp [pairMask]) (by simp [pairMask]) hf)

theorem basic_fail (h : ¬U.Fits a C (actual R c)) :
    ∃ t ∈ basic U c, t.fails a C R := by
  obtain ⟨i,hi,hf|⟨_,hf⟩⟩ := Tree.failed_fits h
  · exact ⟨_,basic_mem.mpr ⟨i,hi,.inl rfl⟩,hf⟩
  · exact ⟨_,basic_mem.mpr ⟨i,hi,.inr rfl⟩,hf⟩

theorem two_fail {p q : Line m} (hp : B p.1 = true) (hq : B q.1 = true)
    (he : minor2 (actual R c) (actual R d) p q ≠ 0) (hl : Live B b) (ho : T.Oriented C b) :
    ∃ t ∈ basic T c ++ basic T d, t.fails (T.predicted C b) C R := by
  have hh : RankTwo B (actual R ∘ twin c d) := ⟨false,true,p,q,hp,hq,he⟩
  obtain ⟨k,hk⟩ := ho.precheck_sparse hl hh
  obtain ⟨t,ht,hf⟩ := basic_fail (c := twin c d k) hk
  exact ⟨t,List.mem_append.mpr (by cases k; exact .inl ht; exact .inr ht),hf⟩

theorem failures_scale {a' : Left m K} {x : K} (hf : t.fails a C R) (hx : x ≠ 0)
    (hi : row a' t.i = x • row a t.i) (hj : row a' t.j = x • row a t.j) :
    t.fails a' C R := by
  let P : Palette m J Unit K := ⟨C,R,fun _ => 0⟩
  change Tag.coeff a P.C (Duo.probe P t.c) t.i t.j t.tag ≠ 0 at hf
  change Tag.coeff a' P.C (Duo.probe P t.c) t.i t.j t.tag ≠ 0
  rw [Tag.decompose] at hf ⊢
  rw [hi,hj,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_apply,Matrix.smul_apply,
    smul_eq_mul,smul_eq_mul,← mul_add]
  exact mul_ne_zero hx hf

theorem locked_fail (hw : Inside W B) (ha : ∀ i, B i = true → row a i ≠ 0)
    (hl : Live W (actual R c)) (ho : U.Oriented C (actual R c))
    (ht : t.On W) (hf : t.fails (U.predicted C (actual R c)) C R) :
    ∃ k ∈ t :: basic U c, k.fails a C R := by
  by_cases he : U.Fits a C (actual R c)
  · obtain ⟨x,hx⟩ := ho.predict_of_fits hl he
    have hn : x ≠ 0 := fun hz => ha _ (hw _ ht.1) ((hx _ ht.1).trans (by rw [hz,zero_smul]))
    exact ⟨t,by simp,failures_scale hf hn (hx _ ht.1) (hx _ ht.2)⟩
  · obtain ⟨k,hk,hf⟩ := basic_fail he
    exact ⟨k,List.mem_cons_of_mem _ hk,hf⟩

end Target
end Rank2.Forest
