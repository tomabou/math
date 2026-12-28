import GMP.Queries.Digit.Step

/-!
# Simulation of the two notifications

The removal message refers to the original full record. Only its slot
is needed to find the two neighbors. Unused payloads may be arbitrary.
-/

namespace GMP.Queries.Digit.Dynamic

open GMP.Structures GMP.Structures.Mutations GMP.Structures.GroupBy

variable {A R : Type} {M F j N : ℕ} {f : A → List R}
  {x : Row A} {xs l r : List (Row A)} {u : Local A}

structure Own (M F j N : ℕ) (u : Local A) (xs : List (Row A)) : Prop where
  config : u.1.1 = (M,F,F^j)
  index : Files.Contains M slot xs u.1.2
  order : Rings.Stored M (N*F) slot (name F (F^j)) xs u.2

def Emits (F j N : ℕ) (xs ys : List (Row A)) (p : Notice A) : Prop :=
  Effect p.1 (tips F j N xs) (tips F j N ys) ∧ Effect p.2 (next F j N xs) (next F j N ys)

def readSide (M i : ℕ) (d : Row A) (a : Array (Row A)) : Side A :=
  (Files.probe (M,i,d,a)).1

theorem read_left {k : Row A → ℕ} {i : ℕ} {a : Array (Row A)}
    (h : Files.Contains M slot xs a) (inl : l ⊆ xs) (d : Row A) :
    asOption (readSide M (Rings.gap M slot k l r i).1 d a) = (part k l i).getLast? := by
  have e := h.probe_spec (o := (part k l i).getLast?)
    (fun _ hy => inl (mem_part.mp (List.mem_of_mem_getLast? hy)).1) d i
  unfold Rings.gap Rings.group
  rw [List.getLast?_map]
  exact e

theorem read_right {k : Row A → ℕ} {i : ℕ} {a : Array (Row A)}
    (h : Files.Contains M slot xs a) (inr : r ⊆ xs) (d : Row A) :
    asOption (readSide M (Rings.gap M slot k l r i).2 d a) = (part k r i).head? := by
  have e := h.probe_spec (o := (part k r i).head?)
    (fun _ hy => inr (mem_part.mp (List.mem_of_mem_head? hy)).1) d i
  unfold Rings.gap Rings.group
  rw [List.head?_map]
  exact e

theorem examine_val (z : Gap A) :
    (examine z).1 = (notify (z.1.2,readSide z.1.1.1.1 z.2.1.1 z.1.2.2 z.1.1.2,
      readSide z.1.1.1.1 z.2.1.2 z.1.2.2 z.1.1.2)).1 := rfl

theorem Own.push (h : Own M F j N u xs) (pos : 0 < F)
    (legal : Legal M F j N f (↑(x::xs))) :
    let z := (change (u,true,x)).1
    Own M F j N z.1 (x::xs) ∧ Emits F j N xs (x::xs) z.2 := by
  obtain ⟨⟨q,a⟩,d⟩ := u
  obtain ⟨config,idx,ord⟩ := h
  change q = _ at config
  subst q
  have small : slot x < M := (legal.good x (by simp)).1
  have bound := legal.key pos x (by simp)
  have absent : slot x ∉ xs.map slot := by simpa using
    (Multiset.nodup_cons.mp (show (slot x ::ₘ (xs : Multiset (Row A)).map slot).Nodup from legal.distinct)).1
  have linked := ord.push_spec x small bound absent
  simp only [change,Cost.bind_val,update_push,finish_val]
  refine ⟨⟨rfl,idx.fresh small absent,linked.2⟩,?_⟩
  rw [examine_val]
  apply notice_push bound
  rw [show (Rings.push ((M+name F (F^j) x,slot x),d)).1.1 = _ from linked.1]
  exact read_right idx (List.Subset.refl _) _

theorem Own.pop (h : Own M F j N u (l++x::r)) (pos : 0 < F)
    (legal : Legal M F j N f (↑(l++x::r))) :
    let z := (change (u,false,x)).1
    Own M F j N z.1 (l++r) ∧ Emits F j N (l++x::r) (l++r) z.2 := by
  obtain ⟨u,d⟩ := u
  have linked := h.order.pop_spec
  have bound := legal.key pos x (by simp)
  simp only [change,Cost.bind_val,update_pop,finish_val]
  refine ⟨⟨h.config,h.index.remove,linked.2⟩,?_⟩
  rw [examine_val]
  apply notice_pop bound
  · rw [show (Rings.pop (slot x,d)).1.1 = _ from linked.1,h.config]
    exact read_left h.index (fun _ e => List.mem_append.mpr (.inl e)) _
  · rw [show (Rings.pop (slot x,d)).1.1 = _ from linked.1,h.config]
    exact read_right h.index (fun _ e => List.mem_append.mpr (.inr (List.mem_cons_of_mem _ e))) _

theorem Own.step (h : Own M F j N u xs) (pos : 0 < F)
    {c : Command (Row A)} {y : Multiset (Row A)}
    (legal : Legal M F j N f (↑xs)) (out : Legal M F j N f y)
    (e : Toggle c (↑xs) y) :
    let z := (change (u,c)).1
    ∃ ys : List (Row A), ↑ys = y ∧ Own M F j N z.1 ys ∧ Emits F j N xs ys z.2 := by
  obtain ⟨b,x⟩ := c
  cases b
  · change (xs : Multiset _) = x ::ₘ y at e
    have mem : x ∈ xs := Multiset.mem_coe.mp (e ▸ Multiset.mem_cons_self _ _)
    obtain ⟨l,r,rfl⟩ := List.append_of_mem mem
    have eq : ((l++r : List _) : Multiset _) = y := by
      change (l : Multiset (Row A)) + (x ::ₘ (r : Multiset (Row A))) = x ::ₘ y at e
      rw [Multiset.add_cons,Multiset.cons_inj_right] at e
      exact e
    exact ⟨l++r,eq,h.pop pos legal⟩
  · change y = x ::ₘ (xs : Multiset _) at e
    subst y
    exact ⟨x::xs,rfl,h.push pos out⟩

end GMP.Queries.Digit.Dynamic
