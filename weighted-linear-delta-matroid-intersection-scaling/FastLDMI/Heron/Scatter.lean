import FastLDMI.Heron.Prior

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Heron
open Global.Finder Arms Polar Star Crane Pulse
noncomputable section
variable {U K : Type} [Fintype U] [DecidableEq U] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d e : Finset U} {l : List U}
variable {r : Fin l.length → U} {t : Plan S h l r} {y z : Fin l.length} {u v : Finset (V l)}
variable {M : List (V l)} {c : Crown S h l M} {b : V l}
attribute [local instance 2000] instBEqOfDecidableEq
variable {R : List (V l)} {D : Axis (V l)} {w₀ : Axis U} {n : ℕ}


namespace Write
variable {X I Y : Type} [DecidableEq I] {L : List X} {u : I → Y}
    {p : X → Pulse (Option (I × Y))} {i : I} {v : Y}

def store (b : Option (I × Y)) (u : I → Y) : Pulse (I → Y) :=
  Pulse.cases b (fun _ => ref u) (fun a => do
    let i ← Pulse.fst a
    let y ← Pulse.snd a
    Pulse.put u i y)

def applyAll (L : List X) (u : I → Y) (p : X → Pulse (Option (I × Y))) :=
  roll L p u store

theorem cost (L : List X) (u : I → Y) (b : ∀ x, (p x).time ≤ n) :
    (applyAll L u p).time ≤ 3+L.length*(n+13+6) := by
  refine roll_le _ _ _ b ?_
  rintro (_|⟨i,y⟩) u <;>
    simp [store,Pulse.cases,Pulse.fst,Pulse.snd,Pulse.put,Pulse.link]

theorem sound (L : List X) (u : I → Y) (p : X → Pulse (Option (I × Y))) (i : I) :
    ((applyAll L u p).val i = u i ∧ ∀ x ∈ L, ∀ v, (p x).val ≠ some (i,v)) ∨
    ∃ x ∈ L, (p x).val = some (i,(applyAll L u p).val i) := by
  induction L with
  | nil => exact .inl ⟨rfl,by simp⟩
  | cons x L ih =>
    have step (e : ∀ v, (p x).val ≠ some (i,v)) :
        (applyAll (x::L) u p).val i = (applyAll L u p).val i := by
      unfold applyAll;rw [roll]
      cases g : (p x).val with
      | none => rfl
      | some b =>
        obtain ⟨j,y⟩ := b
        have n : i ≠ j := by rintro rfl;exact e y g
        exact Function.update_of_ne n _ _
    by_cases g : ∃ v, (p x).val = some (i,v)
    · obtain ⟨b,e⟩ := g
      refine .inr ⟨x,List.mem_cons_self,rfl.trans ?_⟩
      unfold applyAll;rw [roll,e]
      change _ = some (i,Function.update (applyAll L u p).val i b i)
      rw [Function.update_self]
    push Not at g
    rw [step g]
    rcases ih with ⟨m,t⟩|⟨j,k,r⟩
    · exact .inl ⟨m,by rw [List.forall_mem_cons];exact ⟨g,t⟩⟩
    exact .inr ⟨j,List.mem_cons_of_mem _ k,r⟩

theorem set (u : I → Y) (a : ∃ x ∈ L, (p x).val = some (i,v))
    (b : ∀ x ∈ L, ∀ y, (p x).val = some (i,y) → y = v) : (applyAll L u p).val i = v := by
  rcases sound L u p i with ⟨_,h⟩|⟨j,m,e⟩
  · obtain ⟨x,g,z⟩ := a
    exact (h _ g v z).elim
  exact b _ m _ e

theorem unchanged (u : I → Y) (a : ∀ x ∈ L, ∀ v, (p x).val ≠ some (i,v)) :
    (applyAll L u p).val i = u i := by
  rcases sound L u p i with ⟨h,_⟩|⟨j,m,e⟩
  · exact h
  exact (a _ m _ e).elim

end Write

end
end FastLDMI.Heron
