import FastLDMI.Arms.TJ.Loom.Grade
import FastLDMI.Arms.TJ.Shield.Print

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Loom

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c u : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {W : Site V K} {Q R : List (Site V K)} {z y : ℕ}
    {b : ℕ} {G : TF.Book V K b} {price : V → ℤ} {o : Extended.Reply V K}
    {U U' U'' : List (TF.Entry V K)} {e e' : TF.Entry V K}
    {P L M : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {tgt : Fin n → Finset V} {l : ℕ}
    {C : Board (Fin n) K} {J : List (Label (Fin n) K)} {T : List (Fin n × Fin n)}
open Shield

variable {N N' : List (Block V K)} {Z : Block V K}

variable {Q : Fin n → ℤ} {R : Fin n → Cell V}

theorem table_row (g : Grid B f v P C) (b : March h B s (sites P) ∅)
    (u : TF.Table P R) {i j : Fin n} (y : C.2 i j ≠ 0) :
    (R j).pivot ∈ s ∧ B (R j).pivot ⬝ᵥ v i ≠ 0 := by
  obtain ⟨X,m,t⟩ := g.all i
  obtain ⟨L,H,rfl⟩ := List.append_of_mem m
  obtain ⟨Y,l,a⟩ := g.sparse L X H rfl i t j y
  have r := List.mem_append_left (X::H) l
  obtain ⟨d,z,_⟩ := b.member (X:=Y.site) (List.mem_map_of_mem r)
  rw [u.atCell _ r _ (Band.mem a)]
  rw [g.prior _ _ _ rfl i t _ l _ a] at y
  exact ⟨z d.mem,y⟩

theorem palette (a : ∀ i, Fiber s price (Q i) (v i)) (e : ∀ i, Supp s (v i))
    (r : V → K) (m : Mono s price r)
    {i j : Fin n} (y : r ⬝ᵥ v i ≠ 0) (z : r ⬝ᵥ v j ≠ 0) : Q i = Q j := by
  obtain ⟨u,b,d,f⟩ := contact (a i) (e i) y
  obtain ⟨w,l,g,x⟩ := contact (a j) (e j) z
  exact f.symm.trans ((m _ b d _ l g).trans x)

theorem blended (g : Grid B f v P C) (b : March h B s (sites P) ∅)
    (u : TF.Table P R) (m : Mono s price f) (p : Colors B s price)
    (a : ∀ i, Fiber s price (Q i) (v i)) (e : ∀ i, Supp s (v i)) :
    Coherent C Q := by
  have v (i) : C.1 i = f ⬝ᵥ v i := by
    obtain ⟨X,y,h⟩ := g.all i
    obtain ⟨_,_,z⟩ := List.append_of_mem y
    exact g.line _ _ _ z i h
  constructor
  · intro i j w r
    rw [v i] at w
    rw [v j] at r
    exact palette a e f m w r
  intro i j k w r
  obtain ⟨x,y⟩ := table_row g b u w
  refine palette a e _ ?_ y (table_row g b u r).2
  intro i c d j l z
  have i' := p _ x i c d
  have j' := p _ x j l z
  omega

theorem Links.uniform [DecidableEq K] {F : TF.Book V K J.length} (z : Links h B A.zone D m c v tgt 0 N P)
    (a : TF.Complete h B A v tgt P C T J F) (b : Uniform C J)
    (q : Colors B A.zone price) (w : Mono A.zone price A.normal) :
    ∀ i, Mono A.zone price (F.arm i) := by
  obtain ⟨Q,x,y⟩ := z.tones q a.slice.march
  exact b.mono (blended a.grid a.slice.march (z.table A.pivot) w q x y) a.toSheet x

end Loom

end
end FastLDMI.Arms.TJ
