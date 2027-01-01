import FastLDMI.Tier.Guard

/-!
# A motion above a protected boundary

The running program is Arbor.advance. The proof here gives its effect
on the more general internal maps of a held forest. Each stage must
stay within the available length above the directory entries.
-/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Tier
open Polar Bundle Arbor Motion
noncomputable section

variable {V U K : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  {P : Book V K} {Y : Bin V K} {C D : V → Prop} {h i j : V}
  {M A N : Polar.Change V K} {e : U → V} {k : U} {q : V → ℤ}
  {x y : Store V K} {u θ : ℤ} {d : Decision V K} {f : V → K}

def Front (P : Book V K) (Y : Bin V K) (C : V → Prop) (h : V) (q : V → ℤ)
    (M : Polar.Change V K) (t : Twig V K) (θ : ℤ) :=
  Stored P Y C h q M t ∧ Guard Y C h t θ

def FuseOn (C : V → Prop) (h : V) (f : V → K) (B : Matrix V V K)
    (M A : Polar.Change V K) :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span C e →
    ∀ k, e k = h → block e M = fuse k (f ∘ e) (B.submatrix e e) * block e A

inductive Tip (P : Book V K) (Y : Bin V K) (C : V → Prop) (h : V) (q : V → ℤ)
    (M : Polar.Change V K) (θ : ℤ) : Twig V K → Prop
  | closed {t} (v : Front P Y C h q M t θ) : Tip P Y C h q M θ t
  | expired {f : V → K} {y : Store V K} {A : Polar.Change V K}
      (low : Cache P Y C y A) (clear : Clear Y C y θ)
      (unit : f h = 1) (allowed : ∀ i, C i → f i ≠ 0 → q h ≤ q i)
      (same : ∀ i, C i → q i = y.q i)
      (map : FuseOn C h f y.B M A) : Tip P Y C h q M θ (.fork 0 f y.toBed y.nodes)

structure Pending (P : Book V K) (Y : Bin V K) (x : Store V K) (M : Polar.Change V K)
    (θ : ℤ) : Prop where
  fixed : ∀ i, x.m (x.m i) = x.m i
  parts : ∀ h, x.m h = h → Tip P Y (fun i => x.m i = h) h x.q M θ (x.nodes h)
  localMap : Local x.m M
  alt : Alt x.B
  border : ∀ i j, x.B i j ≠ 0 → x.m i ≠ x.m j
  price : Respects (-x.q) x.q x.B

structure Move (P : Book V K) (Y : Bin V K) (x : Store V K)
    (M : Polar.Change V K) (d : Decision V K) (u θ : ℤ) : Prop where
  old : Cache P Y All x M
  clear : Clear Y All x θ
  step : u ≤ θ
  time : Stride x d u
  plan : ∃ t c, Plan x.m x.B t x.q c d
  point : ∀ ⦃i⦄, (∀ j, x.m j = x.m i → j = i) → ∀ j, d.group i = d.group j → j = i

def stageMap (x : Store V K) (d : Decision V K) (M : Polar.Change V K) :=
  basis d.forward * slide (d.inside x.B) * M

omit [Fintype V] in
theorem form {x : Bed V K} (a : Seed C h x f) (r : Sheet P C x A)
    (v : FuseOn C h f x.B M A) (p : 0 < u) (g : Shift C h x.q q u)
    (split : ∃ i, C i ∧ x.m i ≠ x.m h) (n : ∀ i, C i → P.mate i ≠ i) :
    Branch P C h q M u f x A := by
  have effect {U : Type} [Fintype U] [DecidableEq U] {e : U → V} {k : U}
      (s : Span C e) (b : e k = h) :
      (P.tile e x.q M).Ordinary ∧ ((P.tile e x.q M).rise k u).Good k := by
    obtain ⟨v₀,t⟩ := r.heads s
    have y : Table.Formation _ (P.parts e x.q A (name (x.m ∘ e))) v₀
        (x.B.submatrix e e) k (f ∘ e) := by
      refine ⟨r.children s t,r.alt s,r.allowed s,a.row s b,?_⟩
      change Power _ (tight (x.q ∘ e) _) _ (exactRow (x.q ∘ e) _ _)
      have z : exactRow (x.q ∘ e) k (f ∘ e) = f ∘ e := by
        ext i
        rw [exactRow]; split
        · rfl
        rename_i m
        exact Eq.symm (by by_contra j; apply m; rw [Function.comp_apply,b]
                          exact a.level _ (s.mem _) j)
      rw [z]
      exact a.spans s _ b _ (fun _ => t _)
    have eq : Table.node _ (P.parts e x.q A (name (x.m ∘ e))) (x.B.submatrix e e) k (f ∘ e) =
        P.tile e x.q M := by rw [Table.node,r.merge s,P.act e x.q A (v s k b)]
    rw [← eq]
    exact ⟨y.ordinary,y.good p⟩
  refine ⟨⟨p,a.center,n,a.parity,⟨a.normalized,fun i y t => (a.level i y t).le⟩,g,?_,?_⟩,
    r,split,v⟩
  · intro U _ _ e s
    obtain ⟨k,b⟩ := s.fill _ a.center
    exact (effect s b).1
  intro U _ _ e s k b
  rw [← P.rise e x.q M k _ (g.view s b)]
  exact (effect s b).2

end
end FastLDMI.Tier
