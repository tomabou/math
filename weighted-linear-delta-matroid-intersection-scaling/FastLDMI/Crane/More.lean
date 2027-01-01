import FastLDMI.Crane.Crown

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


include t
theorem exactly (b : V l) : b ∈ star S h l ↔
    2 < (fiber S h).card ∧ hub S l b = inl h := by
  rcases b with i|y
  · rw [star_left,hub_left]
    have a : tag S l i = inl h ↔ S.hub i = h := by
      refine ⟨fun e => ?_,Plan.base (t:=t)⟩
      by_cases m : i ∈ l
      · obtain ⟨y,_,v⟩ := tag_ghost (S:=S) m
        rw [v] at e;contradiction
      exact inl.inj ((tag_low m).symm.trans e)
    rw [a]
  simp

include w

theorem hub_out : hub S l b ∉ star S h l ↔ b ∉ star S h l := by
  rw [exactly (t:=t),exactly (t:=t),Plan.fixed (w:=w) (t:=t)]

omit t in
theorem side_step (m : S.Allowed d) (n : S.Allowed e) (z : S.Beyond d e)
    (y : i ∈ down S h d) (u : ¬(2 < (fiber S h).card ∧ S.hub i = h)) :
    i ∈ down S h e := by
  obtain ⟨v,j,j₀,j₁,j₂,j₃⟩ := down_mem.mp y
  obtain ⟨k,k₀,k₁,k₂⟩ := z j j₀
  have hh := j₁.trans k₁.symm
  by_cases r : S.hub i = h
  · have a : S.hub k = h := hh.symm.trans r
    have b : k ≠ h := fun g => only n _ k₀ (a.trans g.symm)
    have g := heavy_eq (w:=w) r a (fun e => v (r.trans e.symm)) b (fun t => u ⟨t,r⟩)
    rw [g]
    exact descend _ n k₀
  refine down_mem.mpr ⟨v,k,k₀,hh,j₂.trans ?_,fun a => (r a).elim⟩
  rcases k₂ with rfl|k₂
  · exact le_rfl
  rw [ascent (fun a => r (j₁.trans a)),ascent (fun a => r (hh.trans a))]
  omega

theorem out (m : S.Allowed d) (n : S.Allowed e) (z : S.Beyond d e)
    (y : b ∈ encode S h l d) (u : b ∉ star S h l) : b ∈ encode S h l e := by
  have a : ∀ v ∈ native l (down S h d), v ∉ star S h l → v ∈ native l (down S h e) := by
    intro v s
    obtain ⟨i,p,rfl⟩ := mem_image.mp s
    rw [star_left]
    exact fun g => mem_image_of_mem _ (side_step (w:=w) m n z p g)
  apply Port.spread_mem.mpr
  rcases Port.spread_mem.mp y with ⟨v,s,rfl⟩|p
  · exact .inl ⟨_,a v s ((hub_out (w:=w) (t:=t)).mp u),rfl⟩
  exact .inr (a _ p u)

include c
theorem more (m : S.Allowed d) (n : S.Allowed e) (z : S.Beyond d e) :
    Shoal.More (star S h l) (arms S h l M) (encode S h l d) (encode S h l e) := by
  refine ⟨fun _ y => out (w:=w) (t:=t) m n z y,?_⟩
  intro b y v
  obtain ⟨a₀,a₁⟩ := arm_list.mp v
  obtain ⟨i,rfl,g,p⟩ := (c.occ b).mp a₁
  obtain ⟨j,s,k,w'⟩ := z i ((major_mem (w:=w) (t:=t) m g p).mp y)
  have e := k.trans g
  have q : j ≠ h := fun v => only n _ s (e.trans v.symm)
  have b' := (Crown.left (c:=c)).mpr ⟨e,q⟩
  refine ⟨inl j,(major_mem (w:=w) (t:=t) n e q).mpr s,arm_list.mpr ⟨a₀,b'⟩,?_⟩
  rw [arms,if_pos a₀]
  rcases w' with rfl|w'
  · exact le_rfl
  exact le_of_not_gt fun r => lt_asymm w' (Crown.prefer (c:=c) a₁ b' r)

end
end FastLDMI.Crane
