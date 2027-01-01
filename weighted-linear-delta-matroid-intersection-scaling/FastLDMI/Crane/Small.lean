import FastLDMI.Crane.More

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Crane
open Global.Finder Arms Polar Star
noncomputable section
variable {U K : Type} [Fintype U] [DecidableEq U] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d e : Finset U} {l : List U}
variable {r : Fin l.length → U} {t : Plan S h l r} {y z : Fin l.length} {u v : Finset (V l)}
variable {M : List (V l)} {c : Crown S h l M} {b : V l}
attribute [local instance 2000] instBEqOfDecidableEq


def Solo (H : Finset (V l)) (o : V l → V l) :=
  ∀ i ∉ H, ∃! j, o j = o i ∧ o j ≠ j

include t

theorem tag_orig : tag S l i = inl j ↔ S.hub i = j ∧ i ∉ l := by
  by_cases m : i ∈ l
  · obtain ⟨y,_,e⟩ := tag_ghost (S:=S) m
    simp [e,m]
  simp [tag_low m,m]

theorem tag_link : tag S l i = inr y ↔ i = l.get y := by
  refine ⟨fun e => ?_,fun e => e.symm ▸ Plan.label (t:=t) y⟩
  by_cases m : i ∈ l
  · obtain ⟨z,g,a⟩ := tag_ghost (S:=S) m
    rw [a] at e
    rw [← inr.inj e,g]
  rw [tag_low m] at e;contradiction

include w
theorem ordinary_arm (e : S.hub i = i) (u : inl i ∉ star S h l) :
    ∃! b : V l, hub S l b = inl i ∧ hub S l b ≠ b := by
  obtain ⟨j,m,a₁⟩ := arm (w:=w) e
  have p : j ≠ i := fun a => by
    have g := (tall (w:=w) _).mpr (m.trans a.symm)
    omega
  refine ⟨inl j,⟨(tag_orig (t:=t)).mpr ⟨m,fun v => ?_⟩,
    fun a => p (((Plan.native (w:=w) (t:=t)).mp a).symm.trans m)⟩,?_⟩
  · have b := ((t.mem _).mp v).2;omega
  rintro (b|z) ⟨x,y⟩
  · obtain ⟨k,v⟩ := (tag_orig (t:=t)).mp x
    have g : S.hub b ≠ b := mt (Plan.native (t:=t) (w:=w)).mpr y
    by_cases h₁ : i = h
    · subst h₁
      refine congrArg inl (heavy_eq (w:=w) k m (fun r => g (k.trans r.symm)) p ?_)
      exact fun a => u (star_left.mpr ⟨a,e⟩)
    have c := positive (w:=w) g
    have b₀ : ¬1 < S.height b := fun a => v ((t.mem _).mpr ⟨fun f => h₁ (k.symm.trans f),a⟩)
    exact congrArg inl (unique (w:=w) (k.trans m.symm) (by omega))
  exact (y rfl).elim

theorem small : Solo (star S h l) (hub S l) := by
  intro b m
  have n := (hub_out (w:=w) (t:=t)).mpr m
  have k := Plan.fixed (w:=w) (t:=t) b
  generalize hub S l b = v at n k ⊢
  rcases v with i|y
  · exact ordinary_arm (w:=w) (t:=t) ((Plan.native (w:=w) (t:=t)).mp k) n
  have e := Plan.label (t:=t) y
  refine ⟨inl (l.get y),⟨e,fun a => Sum.inr_ne_inl (e.symm.trans a)⟩,?_⟩
  rintro (j|j) ⟨x,z⟩
  · exact congrArg inl ((tag_link (t:=t)).mp x)
  exact (z rfl).elim

theorem binary (u : ¬2 < (fiber S h).card) : Binary (hub S l) :=
  ⟨Plan.fixed (w:=w) (t:=t),fun i => small (w:=w) (t:=t) i (by simp [star,u])⟩

end
end FastLDMI.Crane
