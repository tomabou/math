import Rank2.UniformForest.InteriorShort
import Rank2.UniformForest.InteriorDemand
import Rank2.UniformForest.Streams

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Queue Forest.Micro

namespace Lists
theorem join {I J : Type} {s : Stream I} {t : Stream J} {k : J → ℕ}
    {e : I → ℕ} {m : ℕ} (hm : ∀i, e i < m)
    (hs : s.Sorted e) (ht : t.Sorted k) :
    (s.merge t).Sorted (Sum.elim e (fun i => m+k i)) := by
  constructor
  · intro i j
    refine Fin.addCases (m:=s.size) (n:=t.size) ?_ ?_ i <;> clear i <;> intro i
    · refine Fin.addCases (m:=s.size) (n:=t.size) ?_ ?_ j <;> clear j <;> intro j hj
      · simp only [Stream.merge,Function.comp_apply,Fin.append_left,Sum.elim_inl]
        exact hs.strict hj
      · simp only [Stream.merge,Function.comp_apply,Fin.append_left,Fin.append_right,
          Sum.elim_inl,Sum.elim_inr]
        exact lt_of_lt_of_le (hm (s.get i)) (Nat.le_add_right ..)
    · refine Fin.addCases (m:=s.size) (n:=t.size) ?_ ?_ j <;> clear j <;> intro j hj
      · change s.size+i.val < j.val at hj
        omega
      · simp only [Stream.merge,Function.comp_apply,Fin.append_right,Sum.elim_inr]
        exact Nat.add_lt_add_left (ht.strict (Nat.lt_of_add_lt_add_left hj)) _

  · rintro (i|j)
    · obtain ⟨a,rfl⟩ := hs.onto i
      exact ⟨a.castAdd t.size,by simp [Stream.merge]⟩
    · obtain ⟨a,rfl⟩ := ht.onto j
      exact ⟨a.natAdd s.size,by simp [Stream.merge]⟩


variable {l : Layout Y} {o : Report Y} {v : Vote m p}

abbrev Pair (Y : Memory m p) (v : Vote m p) :=
  ↥(v.view Y).starts ⊕ Marked (v.view Y).outside

noncomputable def ports : Pair Y v → (v.view Y).Index :=
  Sum.map id which

@[macro_inline] def requests (u : Lists l o) : List (Pair Y o.exterior) :=
  (Stream.merge ⟨_,u.first.get⟩ ⟨_,u.second.get⟩).items

theorem merge_items {I J : Type} (s : Stream I) (t : Stream J) :
    (s.merge t).items = s.items.map Sum.inl ++ t.items.map Sum.inr := by
  simp only [Stream.merge,Stream.items,List.ofFn_fin_append,List.map_ofFn]

theorem ports_eq (u : Lists l o) :
    u.requests.map (ports (v:=o.exterior)) = serial (o.exterior.view Y).order := by
  have hs := u.first.sorted (key:=fun i => i.val.val) (fun _ => rfl)
  have ht := u.second.sorted (key:=fun i => (atRoot Y i.val).val) (fun _ => rfl)
  have hv : (u.first.stream.merge u.second.stream).Sorted (o.exterior.view Y).order :=
    join (fun i => i.val.isLt) hs ht
  rw [← hv.serial_eq,requests,merge_items,merge_items,List.map_append]
  simp only [Stream.items,List.map_ofFn]
  rfl

@[macro_inline] def face (x : Replies Y v) (o : Marked (v.view Y).outside) : Face m :=
  (x.faces.data.get o.val.root).get (by rw [o.val.ok];exact x.faces.full (which o))

theorem face_eq (x : Replies Y v) (o : Marked (v.view Y).outside) :
    face x o = x.answer.face (which o) := by
  unfold face
  simp only [o.val.ok]
  rfl

@[macro_inline] def item (v : Vote m p) (x : Replies Y v) (i : Pair Y v) :
    Request m (Channel p) Unit :=
  match i with
  | .inl z =>
    let a := entry (Y:=Y) v z
    awaken (z.val,a.coord) a.pair.c a.pair.i a.pair.j
      ((x.openers.data.get z.val).get (x.openers.full z))
  | .inr z => Face.request Board.live (ray v z).pair.c (face x z)

theorem item_eq (x : Replies Y v) (i : Pair Y v) :
    item v x i = x.answer.entry (ports i) := by
  rcases i with z|z
  · rfl
  simp only [item,ray_ok,face_eq]
  rfl

end Lists
end Rank2.UniformForest.Interior
