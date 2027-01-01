import FastLDMI.Crane.Chain

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Crane
open Global.Finder Arms Polar Star
noncomputable section
variable {U K : Type} [Fintype U] [DecidableEq U] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d e : Finset U} {l : List U}
variable {r : Fin l.length → U} {t : Plan S h l r} {y z : Fin l.length} {u v : Finset (V l)}


def embed (l : List U) : Points U → Points (V l) := Sum.map id (Sum.map inl inl)
def native (l : List U) (d : Finset U) : Finset (V l) := d.image inl

theorem embed_inj (l : List U) : Function.Injective (embed l) :=
  Sum.map_injective.mpr ⟨Function.injective_id,
    Sum.map_injective.mpr ⟨Sum.inl_injective,Sum.inl_injective⟩⟩

theorem embed_eq (l : List U) (D : Finset Bool) (d : Finset U) :
    (axes D d).image (embed l) = axes D (native l d) := by
  ext v
  rcases v with _|((_|_)|(_|_)) <;> simp [mem_image,Sum.exists,embed,native]

theorem copies (S : Slots U) (h : U) (B : Matrix U U K) (f g : U → K) :
    (way S h).Copies (duplicate S.hub B f g) := by
  intro i j e b
  change S.hub i = S.hub j at e
  rcases b with b|b <;> simp [Track.hub,duplicate,pointer,e]

theorem alt_form (l : List U) (r : Fin l.length → U) (a₀ : Alt B) : Alt (form l r B) := by
  constructor
  · rintro (i|i)
    · exact a₀.diag i
    rfl
  rintro (i|i) (j|j)
  · exact a₀.skew i j
  · change (if i = r j then (1:K) else 0) = - (if i = r j then -1 else 0)
    split <;> simp
  · change (if j = r i then (-1:K) else 0) = - (if j = r i then 1 else 0)
    split <;> simp
  exact (neg_zero (G:=K)).symm

include t
theorem low_at {v : U ⊕ U} (n : ¬(way S h).high (T:=Bool) (inr v)) :
    pointer (hub S l) (Sum.map inl inl v) = inl (pointer S.hub v) := by
  rcases v with i|i
  · exact tag_low (mt (Plan.present (t:=t)).mp (mt Track.high_hub.mpr n))
  rfl

theorem low_cell {b c : Points U} (n : ¬(way S h).high b) (m : ¬(way S h).high c) :
    duplicate S.hub B f g b c =
    duplicate (hub S l) (form l r B) (lift l f) (lift l g) (embed l b) (embed l c) := by
  rcases b with b|b <;> rcases c with c|c <;> simp only [embed,Sum.map_inl,Sum.map_inr,duplicate]
  · rw [low_at (t:=t) m]
    cases b <;> simp [target]
  · rw [low_at (t:=t) n]
    cases c <;> simp [target]
  rw [low_at (t:=t) n,low_at (t:=t) m];rfl

include w

theorem no_hubs (y : Fin l.length) (i : U) :
    form l r B (inr y) (tag S l i) = 0 := by
  by_cases m : i ∈ l
  · obtain ⟨z,_,e⟩ := tag_ghost (S:=S) m
    rw [e];rfl
  rw [tag_low m]
  exact if_neg (Plan.remote (w:=w) (t:=t) _ _)

theorem high_cell {D : Finset Bool} (u : Only S d) (y : Fin l.length)
    {c : Points U} (m : c ∈ axes D d) :
    (way S h).arrow (Track.hub (l.get y)) c =
    duplicate (hub S l) (form l r B) (lift l f) (lift l g)
      (embed l (Track.hub (l.get y))) (embed l c) := by
  have e : pointer (hub S l) (inl (inl (l.get y))) = inr y := Plan.label (t:=t) y
  rcases c with b|(i|i) <;>
    simp only [embed,Track.hub,Sum.map_inl,Sum.map_inr,duplicate,e,Track.arrow]
  · cases b <;> simp [target]
  · exact (by rw [show pointer (hub S l) (inl (inl i)) = tag S l i from rfl,
      no_hubs (w:=w) (t:=t),neg_zero])
  simp only [Plan.follows (w:=w) (t:=t) (u _ (mem_second.mp m))]
  change _ = -(if i = r y then (-1:K) else 0)
  split <;> simp

end
end FastLDMI.Crane
