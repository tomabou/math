import FastLDMI.Tier.Route.Choose

/-! # Reading the contact stored inside each exposed real pair -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Route
open Polar Arbor Traverse Stream MM MM.Schur Polar.Frontier
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j t u : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V} {D : Finset (Fin m)}
  {X : Square K m k} {R : Rect K k m} {Y : Sq K m} {q : V → ℤ}
  {A : Polar.Change (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {x y : Traverse.State V K} {h i l : V}
  {w : Traverse.View V K} {d : ℤ} {a b c p : ℕ} {es : List (Traverse.Entry V K)}
  {α β : Fin k} {f g : Fin m}



open Sectional
variable {C : Fin m → Prop} {J : Finset V} {A₁ A₂ : Polar.Change (Fin m) K}

open Material
variable {G : Sq K (m+n)} {Z : Grid (Fin m) (Fin n) K} {w₀ u₀ : Fin n}
  {Z₀ : Square K m k} {B : Matrix V V K}

open Pulse
variable {T : Twig V K} {O : Bin V K} {P : Book V K} {M : Polar.Change V K}
  {j₀ i₀ : V}


def leaf : Twig V K → Matrix V V K
  | .pair _ J => J
  | _ => 0

def roots (x : Traverse.State V K) : Matrix V V K :=
  Matrix.of fun i j => if x.m i = x.m j then leaf (x.nodes (x.m i)) i j else 0

theorem roots_at (t : x.m i₀ = h) (d : x.m j₀ = h) :
    roots x i₀ j₀ = leaf (x.nodes h) i₀ j₀ := by
  rw [roots,of_apply,t,d,if_pos rfl]

theorem leaf_ok {C : V → Prop} (y : Stored P O C h q M T)
    (u : C i₀) (w : C j₀) :
    (i₀ = j₀ → leaf T i₀ j₀ = 0) ∧ leaf T i₀ j₀ = - leaf T j₀ i₀ ∧
    (leaf T i₀ j₀ ≠ 0 → - q i₀ ≤ q j₀) := by
  cases y with
  | point | fork | held => simp [leaf]
  | pair a b =>
    have v := b.alt a.alt u w
    exact ⟨v.1,v.2,b.price _ _ u w⟩

theorem roots_alt (g : Valid policy x a b) : Alt (roots x) := by
  constructor
  · intro i
    obtain ⟨_,_,w⟩ := g.real i
    rw [roots_at (x:=x) (i₀:=i) (j₀:=i) rfl rfl]
    exact (leaf_ok w (i₀:=i) (j₀:=i) rfl rfl).1 rfl
  intro i j
  by_cases u : x.m i = x.m j
  · obtain ⟨_,_,w⟩ := g.real j
    rw [roots_at u (j₀:=j) rfl,roots_at (i₀:=j) rfl u]
    exact (leaf_ok w (i₀:=i) u (j₀:=j) rfl).2.1
  simp [roots,u,Ne.symm u]

theorem roots_local (x : Traverse.State V K) : Aligned x.m (roots x) := by
  intro i j n
  by_contra t; exact n (if_neg t)

theorem roots_filter (g : Valid policy x a b) : Respects (-x.q) x.q (roots x) := by
  intro i j n
  have y := roots_local x n
  obtain ⟨_,_,w⟩ := g.real j
  rw [roots_at y (j₀:=j) rfl] at n
  exact (leaf_ok w (i₀:=i) y (j₀:=j) rfl).2.2 n

def Track.enriched (z : Track policy F) : Locus policy F := by
  have t := z.valid 0
  refine ⟨z,roots (z.stage 0),?_,?_,roots_local _⟩
  · obtain ⟨_,_,h⟩ := t; exact roots_alt h
  obtain ⟨_,_,h⟩ := t; exact roots_filter h

variable [DecidableEq K]

def readLeaf (r : Axis V) (x : Traverse.State V K) (i j : V) : Pulse K := do
  let m ← ref x.m
  let u ← read m i
  let v ← read m j
  let b ← equal r u v
  test b (fun _ => do
    let t ← ref x.nodes
    let z ← read t u
    let p ← eval (K:=K) (.atom .unpack) z
    view p (fun _ => ref 0) (fun q =>
      view q (fun w => do
        let a ← snd w
        Pulse.cell a i j) (fun _ => ref 0))) (fun _ => ref 0)

omit [Fintype V] in
theorem readLeaf_spec (r : Axis V) (x : Traverse.State V K) (i j : V) :
    (readLeaf r x i j).val = roots x i j ∧ (readLeaf r x i j).time ≤ 64 := by
  simp only [readLeaf,bind_time,bind_val,ref_val,ref_time,Pulse.read,eval,equal,roots,
    of_apply,test_time,test_val,decide_eq_true_eq]
  by_cases t : x.m i = x.m j
  · rw [if_pos t,if_pos t,if_pos t]
    cases x.nodes (x.m i) <;> refine ⟨rfl,?_⟩ <;>
      simp [Micro.Code.time,Micro.Atom.time,view,unpack,Sum.elim,Pulse.snd,cell_time]
  simp [t]

def load (r : Axis V) (x : Traverse.State V K) := Pulse.fill r r (readLeaf r x)

omit [Fintype V] in
theorem load_val (r : Axis V) (x : Traverse.State V K) : (load r x).val = roots x := by
  ext i j; rw [load,fill_val,of_apply]; exact (readLeaf_spec r x i j).1

omit [Fintype V] in
theorem load_time (r : Axis V) (x : Traverse.State V K) :
    (load r x).time ≤ 84*(r.len+1)^2 := by
  exact (fill_time r r (fun i j => (readLeaf_spec r x i j).2)).trans (by nlinarith)


end
end FastLDMI.Tier.Route
