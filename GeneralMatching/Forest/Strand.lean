import GeneralMatching.Forest.Charge

/-! 各項が出発点と辺番号を記す道。末端の点はリストの外で指定する。 -/
namespace GM
open Finset

abbrev Port := ℕ × ℕ
abbrev Ports := List Port
abbrev Steps := ℕ → ℕ → ℕ → Prop
def verts (l : Ports) := l.map Prod.fst
def ids (l : Ports) := l.map Prod.snd

@[simp] theorem verts_cons (i e : ℕ) (l : Ports) : verts ((i,e)::l) = i :: verts l := rfl
@[simp] theorem ids_cons (i e : ℕ) (l : Ports) : ids ((i,e)::l) = e :: ids l := rfl
@[simp] theorem verts_append (l k : Ports) : verts (l++k) = verts l ++ verts k := List.map_append
@[simp] theorem ids_append (l k : Ports) : ids (l++k) = ids l ++ ids k := List.map_append
@[simp] theorem verts_length (l : Ports) : (verts l).length = l.length := List.length_map _
@[simp] theorem ids_length (l : Ports) : (ids l).length = l.length := List.length_map _

inductive Strand (P : Steps) : ℕ → Ports → ℕ → Prop
  | nil (i) : Strand P i [] i
  | cons {i e j k l} : P i e j → Strand P j l k → Strand P i ((i,e)::l) k

structure Ring (P : Steps) (S : Nodes) (l : Ports) : Prop where
  closed : ∃ i, Strand P i l i
  once : (verts l).Nodup
  simple : (ids l).Nodup
  covers : (verts l).toFinset = S
  odd : l.length % 2 = 1
  size : 3 ≤ l.length

variable {P Q : Steps} {l k : Ports} {S : Nodes} {i j a b e : ℕ}

namespace Strand

theorem append (h : Strand P i l j) (t : Strand P j k a) : Strand P i (l++k) a := by
  induction h with
  | nil => exact t
  | cons h _ ih => exact .cons h (ih t)

theorem unappend (h : Strand P i (l++k) j) :
    ∃ a, Strand P i l a ∧ Strand P a k j := by
  induction l generalizing i with
  | nil => exact ⟨i,.nil i,h⟩
  | cons p l ih =>
    rw [List.cons_append] at h
    cases h with
    | cons r t =>
      obtain ⟨a,ha,hb⟩ := ih t
      exact ⟨a,.cons r ha,hb⟩

theorem start (h : Strand P i l j) : i ∈ verts l ∨ i = j := by
  cases h with
  | nil => exact .inr rfl
  | cons => exact .inl List.mem_cons_self

theorem head (h : Strand P i ((a,e)::l) j) :
    i = a ∧ ∃ b, P a e b ∧ Strand P b l j := by
  cases h with
  | cons r t => exact ⟨rfl,_,r,t⟩

theorem link (h : Strand P i l j) (he : e ∈ ids l) :
    ∃ a ∈ verts l, ∃ b, (b ∈ verts l ∨ b = j) ∧ P a e b := by
  induction h with
  | nil => exact (List.not_mem_nil he).elim
  | @cons i d b j l r t ih =>
    rcases List.mem_cons.mp he with rfl|he
    · exact ⟨i,List.mem_cons_self,b,t.start.imp_left (List.mem_cons_of_mem _),r⟩
    obtain ⟨u,hu,v,hv,hp⟩ := ih he
    exact ⟨u,List.mem_cons_of_mem _ hu,v,hv.imp_left (List.mem_cons_of_mem _),hp⟩

theorem change (h : Strand P i l j)
    (s : ∀ a ∈ verts l, ∀ e ∈ ids l, ∀ b, (b ∈ verts l ∨ b = j) → P a e b → Q a e b) :
    Strand Q i l j := by
  induction h with
  | nil => exact .nil _
  | cons r t ih =>
    exact .cons (s _ List.mem_cons_self _ List.mem_cons_self _
      (t.start.imp_left (List.mem_cons_of_mem _)) r)
      (ih fun a ha e he b hb => s a (List.mem_cons_of_mem _ ha) e (List.mem_cons_of_mem _ he)
        b (hb.imp_left (List.mem_cons_of_mem _)))

end Strand

namespace Ring

theorem card (h : Ring P S l) : S.card = l.length := by
  rw [←h.covers,List.toFinset_card_of_nodup h.once,verts_length]

theorem edges (h : Ring P S l) : (ids l).toFinset.card = S.card := by
  rw [List.toFinset_card_of_nodup h.simple,ids_length,h.card]

theorem mem (h : Ring P S l) : i ∈ verts l ↔ i ∈ S := by
  rw [←h.covers,List.mem_toFinset]

theorem base (h : Ring P S l) (t : Strand P i l i) : i ∈ S := by
  cases t with
  | nil => have := h.size; simp at this
  | cons => exact h.mem.mp List.mem_cons_self

theorem rotate (h : Ring P S (l++k)) : Ring P S (k++l) := by
  obtain ⟨i,t⟩ := h.closed
  obtain ⟨j,u,v⟩ := t.unappend
  have p := List.perm_append_comm (l₁:=l) (l₂:=k)
  exact ⟨⟨j,v.append u⟩,(p.map Prod.fst).nodup_iff.mp h.once,
    (p.map Prod.snd).nodup_iff.mp h.simple,
    by rw [verts_append,List.toFinset_append,union_comm,←List.toFinset_append,←verts_append,h.covers],
    by rw [←p.length_eq,h.odd],by rw [←p.length_eq]; exact h.size⟩

theorem point (h : Ring P S l) (hi : i ∈ S) :
    ∃ e k, Ring P S ((i,e)::k) ∧ l.Perm ((i,e)::k) := by
  obtain ⟨⟨_,e⟩,hm,rfl⟩ := List.mem_map.mp (h.mem.mpr hi)
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hm
  exact ⟨e,b++a,h.rotate,List.perm_append_comm⟩

theorem uncons (h : Ring P S ((i,e)::l)) :
    ∃ j, P i e j ∧ Strand P j l i ∧ j ∈ verts l ∧ i ≠ j := by
  obtain ⟨u,t⟩ := h.closed
  obtain ⟨rfl,j,hp,hj⟩ := t.head
  have hm : j ∈ verts l := by
    cases hj with
    | nil => have := h.size; simp at this
    | cons => exact List.mem_cons_self
  exact ⟨j,hp,hj,hm,fun he => (List.nodup_cons.mp h.once).1 (he.symm ▸ hm)⟩

theorem link (h : Ring P S l) (he : e ∈ ids l) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ P a e b := by
  obtain ⟨⟨a,_⟩,hm,rfl⟩ := List.mem_map.mp he
  obtain ⟨v,w,rfl⟩ := List.mem_iff_append.mp hm
  have rh := h.rotate
  obtain ⟨b,hp,_,hb,ne⟩ := rh.uncons
  exact ⟨a,rh.mem.mp List.mem_cons_self,b,rh.mem.mp (List.mem_cons_of_mem _ hb),ne,hp⟩

theorem change (h : Ring P S l)
    (s : ∀ a ∈ S, ∀ e ∈ ids l, ∀ b ∈ S, P a e b → Q a e b) : Ring Q S l := by
  obtain ⟨i,t⟩ := h.closed
  exact ⟨⟨i,t.change (fun a ha e he b hb => s a (h.mem.mp ha) e he b
    (hb.elim (fun k => h.mem.mp k) (fun eq => eq.symm ▸ h.base t)))⟩,
    h.once,h.simple,h.covers,h.odd,h.size⟩

end Ring
end GM
