import FastLDMI.Jet.Line

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Jet
open Global.Finder Heavy Drift
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {s : Slots V} {h i j k p y : V} {f g x : V → K} {B : Matrix V V K}
    {q : V → ℤ} {a : ℤ} {d : Finset V} {l m n L γ : ℕ}
    {w : Problem s B f h q a}
    {u : Record V K} {M : Machine V K} {J : List V}

variable {R b c b' c' : ℕ} {z₁ : First (F s B h f) R}
    {r : Guide s B f h u J}

variable {z z' : Rod V K} {P T D : List (Rod V K)}


namespace Line
include w z₁ r

theorem left (e : Line s q u J (P ++ [z])) (v : Spot s B h f u z.start R b c) :
    P.length ≤ c := by
  induction P using List.reverseRecOn generalizing z b c with
  | nil => simp
  | append_singleton P x ih =>
    obtain ⟨a,d,x'⟩ := List.pairwise_append.mp e.order
    have g := e.good x (by simp)
    obtain ⟨b',c',p⟩ := spot (z₁:=z₁) (w:=w) (r:=r) g.start g.left
    obtain ⟨m,n,p'⟩ := spot (z₁:=z₁) (w:=w) (r:=r) g.stop g.right
    have t := (p.ordered (z₁:=z₁) (w:=w) (r:=r) (v':=p') g.start g.stop g.order).1
    have k := x' _ (by exact List.mem_append_right _ (List.mem_singleton_self x)) z (by simp)
    have h' := (p'.rise (z₁:=z₁) (w:=w) (r:=r) (v':=v) (e.good z (by simp)).start k.1 k.2).1
    have := ih (e.sub (List.sublist_append_left _ _)) p
    rw [List.length_append,List.length_singleton]
    omega

theorem right (e : Line s q u J (z :: T)) (v : Spot s B h f u z.stop R b c) :
    T.length ≤ b := by
  induction T generalizing z b c with
  | nil => simp
  | cons x T ih =>
    have g := e.good x (by simp)
    obtain ⟨b',c',p⟩ := spot (z₁:=z₁) (w:=w) (r:=r) g.start g.left
    obtain ⟨m,n,p'⟩ := spot (z₁:=z₁) (w:=w) (r:=r) g.stop g.right
    have t := (p.ordered (z₁:=z₁) (w:=w) (r:=r) (v':=p') g.start g.stop g.order).2
    have k := (List.pairwise_cons.mp e.order).1 x (by simp)
    have h' := (v.rise (z₁:=z₁) (w:=w) (r:=r) (v':=p) g.start k.1 k.2).2
    have := ih (e.sub (List.sublist_cons_self _ _)) p'
    rw [List.length_cons]
    omega
end Line


end
end FastLDMI.Jet
