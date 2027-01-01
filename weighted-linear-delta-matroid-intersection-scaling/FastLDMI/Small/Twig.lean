import FastLDMI.Small.Parts

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}

variable {t : Twig V K}

def tree (h : V) (q : V → ℤ) (t : Twig V K) : Store V K :=
  ⟨⟨fun _ => h,q,0⟩,fun _ => t⟩

theorem tree_region (s : V → Prop) (h : V) : region s (fun _ : V => h) h = s := by
  ext; simp [region]

theorem tree_forest (z : Real P (inside C) h q L t) (s : Alt P.mat) :
    Forest P (inside C) (tree h q t) L := by
  refine ⟨⟨fun _ _ => rfl,?_,fun _ _ _ _ _ => rfl,
    fun _ _ _ _ n => (n rfl).elim,?_⟩,?_⟩
  · intro i _
    simp only [tree,tree_region]; exact z.face s
  · intro U _ _ e v; ext i j; simp [tree,exterior]
  intro i _
  simp only [tree,tree_region]; exact z

theorem tree_normal (z : Tier.Clipped r .empty (inside C) h t) :
    Tier.Normal r .empty (inside C) (tree h q t) := by
  intro i _
  simp only [tree,tree_region]; exact z

def extra (P Q : Input V K) (C : Finset V) :=
  ∑ i ∈ C, (Q.pay i - P.pay i)

theorem increase_eq (P Q : Input V K) (s : Span (inside C) e) : increase P Q e = extra P Q C := by
  unfold increase extra
  exact sum_bij (fun i _ => e i) (fun i _ => s.mem i) (fun i _ j _ d => s.inj d)
    (fun j t => by obtain ⟨i,d⟩ := s.fill j t; exact ⟨i,mem_univ _,d⟩) (fun _ _ => rfl)

theorem extra_mono (s : Raise P Q (inside C)) (g : D ⊆ C) : extra P Q D ≤ extra P Q C :=
  sum_le_sum_of_subset_of_nonneg g fun i a _ => sub_nonneg.mpr (s.more i a)

structure Scope (r B : ℕ) (P Q : Input V K) (C D : Finset V) (h : V) (q : V → ℤ)
    (L : Matrix V V K) (t : Twig V K) : Prop where
  valid : Real P (inside C) h q L t
  clipped : Tier.Clipped r .empty (inside C) h t
  ordinary : ∀ i ∈ C, P.mate i ≠ i
  bound : C.card < r
  raise : Raise P Q (inside C)
  parity : ∀ i ∈ C, (Q.pay i - P.pay i) % 2 = (Q.pay (P.mate i) - P.pay (P.mate i)) % 2
  closed : ∀ i ∈ C, P.mate i ∈ D ↔ i ∈ D
  fixed : ∀ i ∈ C, i ∉ D → Q.pay i = P.pay i
  limit : extra P Q C ≤ B

theorem Scope.root (z : Scope r B P Q C D h q L t) : h ∈ C := (z.valid.face z.raise.alt).center

theorem Scope.forest (z : Scope r B P Q C D h q L t) :
    Forest P (inside C) (tree h q t) L := tree_forest z.valid z.raise.alt

theorem Given.zone (w : Given r A P Q C D h x L) :
    region (inside C) x.m (x.m h) = inside C := by
  ext i; exact ⟨And.left,fun a => ⟨a,(w.one i a).trans (w.one h w.root).symm⟩⟩

theorem Given.scope (w : Given r A P Q C D h x L) :
    Scope r (A*D.card) P Q C D h x.q L (x.nodes h) := by
  have z := w.forest.stored h w.root
  have c := w.normal h w.root
  rw [w.zone,w.one h w.root] at z c
  exact ⟨z,c,w.ordinary,w.bound,w.raise,w.parity,w.closed,w.fixed,
    by rw [Nat.cast_mul]; exact w.limit⟩

inductive Story (V K : Type) where
  | quiet
  | patch (children : V → Story V K) (start : Store V K) (log : List (Leap.Entry V K))

structure Answer (V K : Type) where
  out : Store V K
  rotation : Matrix V V K
  story : Story V K

structure Solved (r : ℕ) (P Q : Input V K) (C : Finset V) (h : V) (q : V → ℤ)
    (L : Matrix V V K) (t : Twig V K) (w : Answer V K) (M : Matrix V V K) : Prop where
  forest : Forest Q (inside C) w.out M
  normal : Tier.Normal r .empty (inside C) w.out
  above : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span (inside C) e →
    Bounds e q w.out.q L M 0 (increase P Q e)
  rotated : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span (inside C) e →
    w.rotation.submatrix e e = bridge M L e


end
end FastLDMI.Small
