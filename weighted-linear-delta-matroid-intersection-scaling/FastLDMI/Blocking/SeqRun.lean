import FastLDMI.Blocking.Tally
import FastLDMI.MM.Compact

/-! Structural list loops. List deconstruction pays tag read, branch,
head, tail. A nonempty list node stores a tag and two references.
The subroutine arguments below are always instantiated by fixed
scalar programs or structural loops in the assembly code. -/
namespace FastLDMI.Blocking.Emit.Seq
open MM Forest
variable {A B C X : Type} {N P T : ℕ}


def count : List A → Result ℕ
  | [] => ⟨0,2+1⟩
  | _::L =>
    let r := count L
    ⟨r.value+1,2+1+1+r.cost+1⟩

def join (v : List B) : List B → Result (List B)
  | [] => ⟨v,2+1⟩
  | i::L =>
    let r := join v L
    ⟨i::r.value,2+2+1+r.cost+3⟩

def maps (f : A → Result B) : List A → Result (List B)
  | [] => ⟨[],2+1⟩
  | i::L =>
    let h := f i
    let r := maps f L
    ⟨h.value::r.value,2+2+1+h.cost+1+r.cost+3⟩

def stitch (f : A → Result (List B)) : List A → Result (List B)
  | [] => ⟨[],2+1⟩
  | i::L =>
    let h := f i
    let r := stitch f L
    let z := join r.value h.value
    ⟨z.value,2+2+1+h.cost+1+r.cost+2+z.cost⟩

def select (f : A → Result Bool) : List A → Result (List A)
  | [] => ⟨[],2+1⟩
  | i::L =>
    let h := f i
    let r := select f L
    if h.value then ⟨i::r.value,2+2+1+h.cost+1+r.cost+1+3⟩
    else ⟨r.value,2+2+1+h.cost+1+r.cost+1+1⟩

theorem count_eq (L : List A) : count L = ⟨L.length,3+5*L.length⟩ := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [count,ih,List.length_cons,Result.mk.injEq,true_and]
    omega

theorem join_eq (u v : List B) : join v u = ⟨u++v,3+8*u.length⟩ := by
  induction u with
  | nil => rfl
  | cons i L ih =>
    simp only [join,ih,List.length_cons,List.cons_append,Result.mk.injEq,true_and]
    omega

theorem maps_spec (f : A → Result B) (L : List A) (g : A → B) (w : A → ℕ)
    (v : ∀ i, (f i).value = g i) (h : ∀ i ∈ L, (f i).cost ≤ w i) :
    (maps f L).value = L.map g ∧ (maps f L).cost ≤ 3+9*L.length+tally L w := by
  induction L with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i L ih =>
    obtain ⟨a,b⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    have := h _ List.mem_cons_self
    simp only [maps,v,a,List.map_cons,List.length_cons,tally_cons]
    exact ⟨trivial,by omega⟩

theorem maps_le (f : A → Result B) (L : List A) (g : A → B)
    (v : ∀ i, (f i).value = g i) (h : ∀ i, (f i).cost ≤ T) :
    (maps f L).value = L.map g ∧ (maps f L).cost ≤ 3+(9+T)*L.length := by
  simpa only [tally_const,add_mul,add_assoc] using
    maps_spec f L g (fun _ => T) v (fun i _ => h i)

theorem stitch_spec (f : A → Result (List B)) (L : List A) (g : A → List B) (w : A → ℕ)
    (v : ∀ i, (f i).value = g i) (h : ∀ i ∈ L, (f i).cost ≤ w i) :
    (stitch f L).value = L.flatMap g ∧
      (stitch f L).cost ≤ 3+11*L.length+tally L w+8*(L.flatMap g).length := by
  induction L with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i L ih =>
    obtain ⟨a,b⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    have := h _ List.mem_cons_self
    simp only [stitch,v,a,List.flatMap_cons,List.length_cons,tally_cons,join_eq,List.length_append]
    exact ⟨trivial,by omega⟩

theorem stitch_le (f : A → Result (List B)) (L : List A) (g : A → List B)
    (v : ∀ i, (f i).value = g i) (h : ∀ i, (f i).cost ≤ T) :
    (stitch f L).value = L.flatMap g ∧
      (stitch f L).cost ≤ 3+(11+T)*L.length+8*(L.flatMap g).length := by
  simpa only [tally_const,add_mul,add_assoc] using
    stitch_spec f L g (fun _ => T) v (fun i _ => h i)

theorem select_le (f : A → Result Bool) (L : List A) (g : A → Bool)
    (v : ∀ i, (f i).value = g i) (h : ∀ i, (f i).cost ≤ T) :
    (select f L).value = L.filter g ∧
      (select f L).cost ≤ 3+(10+T)*L.length := by
  induction L with
  | nil => exact ⟨rfl,by simp [select]⟩
  | cons i L ih =>
    obtain ⟨a,b⟩ := ih
    have := h i
    simp only [select,v,a,List.filter_cons,List.length_cons,mul_add,mul_one]
    split <;> exact ⟨rfl,by simp only; omega⟩

def product (u : List A) (v : List B) :=
  stitch (fun i => maps (fun j => ⟨(i,j),2⟩) v) u

theorem product_spec (u : List A) (v : List B) :
    (product u v).value = u ×ˢ v ∧
      (product u v).cost ≤ 3+14*u.length+19*(u ×ˢ v).length := by
  have h (i : A) := maps_le (T:=2) (fun j => ⟨(i,j),2⟩) v (fun j => (i,j))
    (fun _ => rfl) (fun _ => le_rfl)
  obtain ⟨e,t⟩ := stitch_le (fun i => maps (fun j => ⟨(i,j),2⟩) v) u
    (fun i => v.map fun j => (i,j)) (fun i => (h i).1) (fun i => (h i).2)
  refine ⟨e,t.trans ?_⟩
  change 3+(11+(3+(9+2)*v.length))*u.length+8*(u ×ˢ v).length ≤ _
  rw [List.length_product]
  exact le_of_eq (by ring)
end FastLDMI.Blocking.Emit.Seq
