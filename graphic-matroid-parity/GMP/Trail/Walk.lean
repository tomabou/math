import GMP.Panels.CodeForest

/-!
# A simple path for every original input position

Each entry of a path gives a raw unit followed by the position
carrying it as the first term of a code. The second term supplies
the next raw unit, if present. The strict rank is a proof witness
and does not have to be computed.
-/

namespace GMP.Trail

open GMP.Graphic GMP.Search GMP.Panels UMP.HI

variable {V : Type} {c : Config V} {p : V → Physical.Code V}
  {i j x y a b : V} {l u v : List (V × V)}

inductive Walk (p : V → Physical.Code V) : V → List (V × V) → Prop where
  | last {i x : V} (code : p x = (some i,none)) : Walk p i [(i,x)]
  | step {i j x : V} (code : p x = (some i,some j)) {l : List (V × V)} (tail : Walk p j l) :
      Walk p i ((i,x)::l)

namespace Walk

theorem exists_of [Fintype V] (h : Charted.Forest c p) (live : c.real i = true) :
    ∃ l, Walk p i l := by
  obtain ⟨d,inc⟩ := h.rank
  let cap := Finset.univ.sup d
  have le (z : V) : d z ≤ cap := Finset.le_sup (f := d) (Finset.mem_univ _)
  suffices next : ∀ k i, cap < d i + k → c.real i = true → ∃ l, Walk p i l by
    exact next (cap+1) i (by omega) live
  intro k
  induction k with
  | zero =>
    intro i high
    exact (False.elim (by have := le i; omega))
  | succ k ih =>
    intro i high ok
    obtain ⟨x,a⟩ := h.complete i ok
    cases b : (p x).2 with
    | none => exact ⟨_,last (Prod.ext a b)⟩
    | some j =>
      have e : p x = (some i,some j) := Prod.ext a b
      have lt := inc e
      obtain ⟨l,t⟩ := ih j (by omega) (h.paired b).1
      exact ⟨_,step e t⟩

theorem cons (w : Walk p i l) : ∃ x u, l = (i,x)::u ∧ (p x).1 = some i := by
  cases w with
  | last e => exact ⟨_,_,rfl,congrArg Prod.fst e⟩
  | step e _ => exact ⟨_,_,rfl,congrArg Prod.fst e⟩

theorem nonempty (w : Walk p i l) : l ≠ [] := by cases w <;> simp

theorem item (w : Walk p i l) (m : (a,x) ∈ l) : (p x).1 = some a := by
  induction w with
  | last e => cases List.mem_singleton.mp m; exact congrArg Prod.fst e
  | step e t ih =>
    rcases List.mem_cons.mp m with q|q
    · cases q; exact congrArg Prod.fst e
    exact ih q

theorem order (w : Walk p i l) (d : V → ℕ)
    (inc : ∀ {x i j}, p x = (some i,some j) → d i < d j) :
    (∀ a ∈ l, d i ≤ d a.1) ∧ l.Pairwise (fun x y => d x.1 < d y.1) := by
  induction w with
  | last e => simp
  | @step i j x e l w ih =>
    have h := inc e
    have bound (a) (m : a ∈ l) := h.trans_le (ih.1 a m)
    refine ⟨fun a m => ?_,List.pairwise_cons.mpr ⟨bound,ih.2⟩⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact le_rfl
    exact (bound _ m).le

theorem simple (w : Walk p i l) (h : Charted.Forest c p) :
    (l.map Prod.fst).Nodup ∧ (l.map Prod.snd).Nodup := by
  obtain ⟨d,inc⟩ := h.rank
  have k := (w.order d inc).2
  refine ⟨List.pairwise_map.mpr (k.imp fun lt eq => lt.ne (congrArg d eq)),?_⟩
  rw [List.Nodup,List.pairwise_map]
  apply k.imp_of_mem
  rintro ⟨a,x⟩ ⟨b,y⟩ ma mb lt eq
  change x = y at eq
  subst y
  exact lt.ne (congrArg d (Option.some.inj ((w.item ma).symm.trans (w.item mb))))

end Walk
end GMP.Trail
