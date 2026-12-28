import GMP.Queries.Digit.Records

/-!
# Notifications of changed representatives and joins

Both patch values are calculated using just the two neighboring
records. The first patch indexes representatives at the present level.
The second maintains the next level.
-/

namespace GMP.Queries.Digit.Dynamic

open GMP.Cost GMP.Structures.Mutations GMP.Structures.GroupBy

abbrev Notice (A : Type) := Patch (Row A) × Patch (Row (A × A))
abbrev Side (A : Type) := Maybe (Row A)
abbrev Event (A : Type) := Command (Row A) × Side A × Side A

variable {A F : Type}

def notify (z : Event A) : Run (Notice A) :=
  let add := z.1.1
  let x := z.1.2
  let l := z.2.1
  let r := z.2.2
  let single := (true,x)
  let blank := (false,x)
  let dummy := (false,tie x x)
  let after := (r.1,tie x r.2)
  branch (ret add)
    (fun _ => ret ((r,blank,single),dummy,dummy,after))
    (fun _ => branch (ret l.1)
      (fun _ => ret ((blank,blank,blank),(true,tie l.2 x),after,(r.1,tie l.2 r.2)))
      (fun _ => ret ((single,blank,r),after,dummy,dummy)))

theorem notify_checked [Field F] [DecidableEq F] (h : Scalar F A) :
    Checked F (notify (A := A)) := by certify_cost

theorem notify_bound (z : Event A) : (notify z).2 ≤ 2 := by
  cases h : z.1.1 <;> cases k : z.2.1.1 <;> simp [notify,ret,branch,h,k]

def asOption (s : Maybe A) : Option A := if s.1 then some s.2 else none

theorem effect_common {x y : Multiset A} {p : Patch A} (h : Effect p x y) (z : Multiset A) :
    Effect p (z+x) (z+y) := by
  obtain ⟨u,rfl,rfl⟩ := h
  exact ⟨z+u,by ac_rfl,by ac_rfl⟩

variable {x : Row A} {l r : List (Row A)} {a b : Side A}

theorem insert_one (e : asOption b = r.head?) :
    let p := (notify ((true,x),a,b)).1
    Effect p.1 (heads r) (heads (x::r)) ∧
    Effect p.2 (pairs r) (pairs (x::r)) := by
  obtain ⟨q,y⟩ := b
  cases q <;> cases r <;> simp [asOption] at e
  · constructor <;> exact ⟨0,by simp [notify,ret,branch,contents,heads],
      by simp [notify,ret,branch,contents,heads]⟩
  rename_i h t
  subst y
  constructor
  · exact ⟨0,by simp [notify,ret,branch,contents,heads],by simp [notify,ret,branch,contents,heads]⟩
  · exact ⟨pairs (h::t),by simp [notify,ret,branch,contents],by simp [notify,ret,branch,contents]⟩

private theorem remove_head (e : asOption a = none) (d : asOption b = r.head?) :
    let p := (notify ((false,x),a,b)).1
    Effect p.1 (heads (x::r)) (heads r) ∧ Effect p.2 (pairs (x::r)) (pairs r) := by
  obtain ⟨u,w⟩ := a
  obtain ⟨v,y⟩ := b
  cases u <;> simp [asOption] at e
  cases v <;> cases r <;> simp [asOption] at d
  · constructor <;> exact ⟨0,by simp [notify,ret,branch,contents,heads],
      by simp [notify,ret,branch,contents,heads]⟩
  rename_i h t
  subst y
  constructor
  · exact ⟨0,by simp [notify,ret,branch,contents,heads],by simp [notify,ret,branch,contents,heads]⟩
  · exact ⟨pairs (h::t),by simp [notify,ret,branch,contents],by simp [notify,ret,branch,contents]⟩

private theorem remove_link (y : Row A) (e : asOption a = some y)
    (d : asOption b = r.head?) :
    Effect (notify ((false,x),a,b)).1.2 (pairs (y::x::r)) (pairs (y::r)) := by
  obtain ⟨u,w⟩ := a
  obtain ⟨v,z⟩ := b
  cases u <;> simp [asOption] at e
  subst w
  cases v <;> cases r <;> simp [asOption] at d
  · exact ⟨0,by simp [notify,ret,branch,contents],by simp [notify,ret,branch,contents]⟩
  rename_i h t
  subst z
  exact ⟨pairs (h::t),by simp [notify,ret,branch,contents,Multiset.cons_swap],by simp [notify,ret,branch,contents]⟩

theorem remove_one (e : asOption a = l.getLast?) (d : asOption b = r.head?) :
    let p := (notify ((false,x),a,b)).1
    Effect p.1 (heads (l++x::r)) (heads (l++r)) ∧
    Effect p.2 (pairs (l++x::r)) (pairs (l++r)) := by
  induction l with
  | nil => exact remove_head e d
  | cons y l ih =>
    constructor
    · have ha : a.1 = true := by
        cases hb : a.1
        · simp [asOption,hb,List.getLast?_cons] at e
        · rfl
      exact ⟨{y},by simp [heads,notify,ret,branch,ha,contents],
        by simp [heads,notify,ret,branch,ha,contents]⟩
    cases l with
    | nil => exact remove_link _ e d
    | cons w t =>
      rw [List.getLast?_cons_cons] at e
      simpa only [List.cons_append,pairs_cons,Multiset.singleton_add] using
        effect_common (ih e).2 {tie y w}

theorem notice_push {B : ℕ} {k : Row A → ℕ} (bound : k x < B)
    (e : asOption b = (part k r (k x)).head?) :
    let p := (notify ((true,x),a,b)).1
    Effect p.1 (gather B k heads r) (gather B k heads (x::r)) ∧
    Effect p.2 (gather B k pairs r) (gather B k pairs (x::r)) :=
  ⟨insert bound (insert_one e).1,insert bound (insert_one e).2⟩

theorem notice_pop {B : ℕ} {k : Row A → ℕ} (bound : k x < B)
    (e : asOption a = (part k l (k x)).getLast?)
    (d : asOption b = (part k r (k x)).head?) :
    let p := (notify ((false,x),a,b)).1
    Effect p.1 (gather B k heads (l++x::r)) (gather B k heads (l++r)) ∧
    Effect p.2 (gather B k pairs (l++x::r)) (gather B k pairs (l++r)) :=
  ⟨patch bound (remove_one e d).1,patch bound (remove_one e d).2⟩

end GMP.Queries.Digit.Dynamic
