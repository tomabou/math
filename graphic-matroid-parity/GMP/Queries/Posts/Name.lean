import GMP.Queries.Posts.Credit

/-!
# Translating arbitrary exclusions to the current palette

The label being excluded need not even be a slot. In that case
no representative of the palette is suppressed.
-/

namespace GMP.Queries.Posts

open GMP.Cost GMP.Panels GMP.Panels.Dispatch Classes
open GMP.Structures.Mutations

variable {R Y : Type} {f : System R Y} {n : ℕ} {π : Plan f n}
  {x : Date π} {u : Front (Fin n)} {s : State f} {y : Y}
  {a : ArrayOf R} {φ : Equiv.Perm (Fin n)} {k : ℕ}

def translate (v : State f × Ban) : Run Ban :=
  Cost.bind (Registry.label (v.1,v.2.2)) fun t =>
  Cost.bind (Cost.conj v.2.1 t.1) fun ok => ret (ok,t.2)

theorem translate_expr : Expr Bit (translate (f := f)) := by
  certify_cost [Registry.label_expr (S := Full f)]

theorem translate_cost (s : State f) (b : Ban) : (translate (s,b)).2 = 9 := rfl

theorem Holds.off (e : Holds x u s y a φ k) (b : Ban) :
    (translate (s,b)).1.2 < 2^(π.b/2) ∧
    ∀ i : Fin n, allowed (translate (s,b)).1 (φ i).val ↔ (b.1 = true → i.val ≠ b.2) := by
  by_cases p : b.2 < n
  · let j : Fin n := ⟨b.2,p⟩
    have h := e.reg.label j
    change Registry.label (s,b.2) = _ at h
    simp only [translate,h,Cost.bind,Cost.conj,ret,allowed,Bool.and_true]
    refine ⟨lt_of_lt_of_le (φ j).isLt π.fit,fun i => ?_⟩
    have eq : (φ i).val = (φ j).val ↔ i.val = b.2 :=
      ⟨fun a => congrArg Fin.val (φ.injective (Fin.ext a)),
       fun a => congrArg (fun q => (φ q).val) (show i = j from Fin.ext a)⟩
    cases b.1 <;> simp [eq]
  · have h := e.reg.label_outside (not_lt.mp p)
    simp only [translate,h,Cost.bind,Cost.conj,ret,allowed,Bool.and_false]
    refine ⟨by positivity,fun i => ?_⟩
    have ne : i.val ≠ b.2 := by omega
    simp [ne]

def Permitted (u : Front (Fin n)) (ban : Ban) (i : Fin n) :=
  u.keep i = true ∧ (ban.1 = true → (u.tint i).val ≠ ban.2)

def HoldsRow (t : Table R) (d : ℕ) (i : Fin n) (r : R) :=
  (t i.val).1 = d ∧ (r = (t i.val).2.1 ∨ r = (t i.val).2.2)

def Found (t : Table R) (u : Front (Fin n)) (d : ℕ) (ban : Ban) (g : R → Bit) (r : R) :=
  ∃ i, Permitted u ban i ∧ HoldsRow t d i r ∧ g r ≠ 0

theorem Holds.found (e : Holds x u s y a φ k) (t : Table R) (d : ℕ) (ban : Ban) (g : R → Bit)
    (r : R) : Answers t (Registry.rows (Registry.physical φ u)) d (translate (s,ban)).1 g r ↔
    Found t u d ban g r := by
  constructor
  · rintro ⟨q,h,dq,ok,entry,nz⟩
    obtain ⟨i,kept,rfl⟩ := Registry.rows_mem.mp h
    exact ⟨i,⟨kept,((e.off ban).2 _).mp ok⟩,⟨dq,entry⟩,nz⟩
  · rintro ⟨i,⟨kept,ok⟩,⟨di,entry⟩,nz⟩
    exact ⟨_,Registry.rows_mem.mpr ⟨i,kept,rfl⟩,di,((e.off ban).2 _).mpr ok,entry,nz⟩

end GMP.Queries.Posts
