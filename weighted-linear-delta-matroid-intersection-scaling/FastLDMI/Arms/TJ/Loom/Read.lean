import FastLDMI.Arms.TJ.Loom.Stack

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Loom

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c u : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {W : Site V K} {Q R : List (Site V K)} {z y : ℕ}
    {b : ℕ} {G : TF.Book V K b} {price : V → ℤ} {o : Extended.Reply V K}
    {U U' U'' : List (TF.Entry V K)} {e e' : TF.Entry V K}
    {P L M : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {tgt : Fin n → Finset V} {l : ℕ}
    {C : Board (Fin n) K} {J : List (Label (Fin n) K)} {T : List (Fin n × Fin n)}
open Shield

variable {N N' : List (Block V K)} {Z : Block V K}

theorem Part.eval (a : Part h B s D m c W G o) (w : blank (erased D m W.zone) r) :
    (o.api.eval r).result = List.ofFn (fun k => r ⬝ᵥ G.arm k) := by
  rw [a.good.run]
  simp only [project_dot,drop_eq w]

namespace Links

theorem load_at (z : Links h B s D m c v tgt l N P)
    (a : X ∈ P) {i : Fin n} (b : i ∈ X.full) (w : blank (erased D m X.site.zone) r) :
    (load r (flat N)).result[i.val-l]? = some (r ⬝ᵥ v i) := by
  induction z with
  | nil => simp at a
  | @cons l N P Y o d G pos p y u t ih =>
    change (load r (⟨o.pivot,o.api⟩::flat N)).result[i.val-l]? = _
    rw [load]
    rcases List.mem_cons.mp a with e|e
    · subst Y
      let x := List.ofFn (fun k => r ⬝ᵥ G.arm k)
      have m : x.length = d := List.length_ofFn
      obtain ⟨a,b'⟩ := (y.full _).mp b
      change ((r o.pivot :: (o.api.eval r).result.reverse) ++
        (load r (flat N)).result)[i.val-l]? = _
      rw [p.eval w,p.pivot]
      change ((r X.site.pivot :: x.reverse) ++ (load r (flat N)).result)[i.val-l]? = _
      rw [List.getElem?_append_left (by simp [m];omega)]
      rcases mem_insert.mp b with rfl|kk
      · simp [y.cap,u.base,Site.base]
      obtain ⟨k,rfl⟩ := (y.hit _).mp kk
      have t : (pos k).val-l = (d-1-k.val)+1 := by rw [y.atSlot];omega
      rw [t,List.getElem?_cons_succ,List.getElem?_eq_getElem (by rw [List.length_reverse,m];omega),
        List.getElem_reverse,u.vec]
      have e : x.length - 1 - (d-1-k.val) = k.val := by omega
      simp only [x,List.length_ofFn] at e ⊢
      simp [e]
    have k := (t.used i).mpr ⟨X,e,b⟩
    simp only [p.good.run]
    rw [List.getElem?_append_right (by simp;omega)]
    simp only [List.length_cons,List.length_reverse,List.length_ofFn,Nat.sub_sub]
    exact ih e

theorem fill_at (z : Links h B s D m c v tgt 0 N P)
    (a : X ∈ P) {i : Fin n} (b : i ∈ X.full) (w : blank (erased D m X.site.zone) r) :
    (fill n (flat N) r).result i = r ⬝ᵥ v i := by
  have y := z.load_at a b w
  rw [tsub_zero] at y
  simp only [fill,dense,y,Option.getD_some]

theorem fill_row (z : Links h B s D m c v tgt 0 N P)
    (e : March h B s (sites P) ∅) (w : blank (erased D m s) r) :
    (fill n (flat N) r).result = row v r := by
  funext i
  obtain ⟨X,a,b⟩ := z.all i
  have y := (e.member (X:=X.site) (List.mem_map_of_mem a)).2.1
  apply z.fill_at a b
  intro j k
  obtain ⟨m,l,u⟩ := mem_filter.mp k
  exact w _ (mem_filter.mpr ⟨y m,l,y u⟩)

end Links

end Loom

end
end FastLDMI.Arms.TJ
