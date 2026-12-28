import GMP.Panels.Decoder.Ownership

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

namespace Stroke

open GMP.Tour
variable (S : Stroke p)


namespace Timeline

variable {S} {T : Timeline S} {i : Fin (2*p)} {src : Array ℕ} {z : ℕ}

theorem Owners.edit (old : T.Owners i.val src) (cursor : T.Cursor i.val z) :
    T.Owners (i.val+1) (src.setIfInBounds (address (T.pos i)) z) := by
  refine ⟨by simp [old.1],?_⟩
  intro e done
  rcases (T.added _ _).mp done with prev|rfl
  · obtain ⟨w,read,ok⟩ := old.2 _ prev
    have ne : address (T.pos i) ≠ address e := by
      intro eq
      have same : T.pos i = e := address_inj eq
      have lt := (T.before _ _).mp prev
      rw [same] at lt
      exact lt_irrefl _ lt
    exact ⟨w,by simp [ne,read],ok⟩
  obtain ⟨w,rfl,ok⟩ := cursor.location
  exact ⟨w,by simp [old.1,address_lt],ok⟩

def order (T : Timeline S) (idx : Array ℕ) := Encodes idx (address ∘ T.pos)

theorem assembled (old : T.Owners (2*p) src) :
    ∃ B : S.Pins, ∀ x, src[2*x.val]? = some (B.origin x).val ∧
      src[2*x.val+1]? = some (B.dest x).val := by
  choose v read mark using fun e => old.2 e (T.last e)
  exact ⟨⟨fun x => v (x,false),fun x => v (x,true),
      fun x => mark (x,false),fun x => mark (x,true)⟩,
    fun x => ⟨by simpa using read (x,false),by simpa using read (x,true)⟩⟩

end Timeline

end Stroke

end GMP.Panels.Decoder

