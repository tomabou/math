import Rank2.UniformForest.Sensor

/-! Decode a saved discrepancy into an immediate guide or an
indexable list of coefficient tests. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}


abbrev Reply (m p : ℕ) := Option (Guide m (Fin p))

inductive Mission (m p : ℕ)
  | done (z : Reply m p)
  | single (a : Guide m (Fin p))
  | seek (a : Stream (Target m (Fin p)))

namespace Mission

noncomputable def spec (z : Sample A m (Fin p)) : Mission m p → Select A (Reply m p)
  | .done a => .label a
  | .single r => (Flow.label r).attempt
  | .seek s =>
    ((Flow.choose z.flag s.items).bind (fun t => .label t.guide)).attempt

def branch (a : Branch m) : Stream (Fin m) :=
  ⟨a.roots.count a.center,fun i =>
    (a.roots.row a.center i.val).val.getD a.center⟩

theorem branch_eq (a : Branch m) (h : a.roots.Valid) :
    branch a = names ⟨m,a.roots,a.center,h⟩ := by
  unfold branch names
  congr 1
  funext i
  rw [h.row_of a.center i]
  rfl

def build (d : Sheet m) (r : Road m) : Note m p → Mission m p
  | .empty => .done none
  | .outer i j c g _ => .done (some ⟨i,j,three c g⟩)
  | .inner (.self i c g) => .single ⟨i,i,three c g⟩
  | .inner (.two _ _ c g) =>
    .seek ((base r (Navigation.parents d) c).add (base r (Navigation.parents d) g))
  | .inner (.locked a c i j t) =>
    .seek ((Stream.one ⟨i,j,c,t⟩).add ((branch a).twice
      (fun i => ⟨i,i,c,.direct⟩) (fun i => ⟨(a.rows.read i).parent,i,c,.mixed⟩)))

theorem exact {T : Tree B} {a : Note m p} {s : Stamp E B (Fin p)}
    (hr : r.Fits B) (hp : ∀ i, B i = true → (D.read i).parent = T.parent i)
    (hs : Matches s a) (z : Sample A m (Fin p)) :
    spec z (build D r a) = s.lead T z := by
  cases s with
  | free =>
    obtain rfl : a = .empty := hs
    rfl
  | outer i j c d b =>
    obtain rfl : a = .outer i j c d b := hs
    rfl
  | inner v =>
    obtain ⟨a,rfl,h⟩ := hs
    cases v with
    | self i c g =>
      obtain rfl : a = .self i c g := h
      rfl
    | two i j c g =>
      obtain rfl : a = .two i j c g := h
      have he := enumerated (p:=p) (g:=Navigation.parents D) hr (T:=T) hp
      simp only [build,spec,Stream.items_add,he]
      rfl
    | locked W E c b i j t =>
      obtain ⟨a,rfl,ha⟩ := h
      have he := enumerated (g:=Navigation.parents a.rows) (T:=E)
        (r:=⟨m,a.roots,a.center,ha.valid⟩) ha.area ha.parent c
      rw [build,branch_eq a ha.valid,spec,Stream.items_add,Stream.items_one]
      unfold base Navigation.parents at he
      rw [he]
      rfl

end Mission
end Queue
end Rank2.UniformForest
