module

public import Delta.Accounting

/-! Selection uses the original signed weights. Failure loses to every
feasible answer, including answers of negative weight. -/
@[expose] public section

namespace Delta
namespace Accounting
noncomputable section

variable {E F : Type*} [Field F] [Fintype E] [DecidableEq E]

def prefer (w : E → ℤ) (x y : Reply E) : Timed (Reply E) :=
  (tagged x).bind fun p => (tagged y).bind fun q =>
    match p,q with
    | none,b => Timed.tick b
    | a,none => Timed.tick a
    | some U,some V => (score w U).bind fun a => (score w V).bind fun b =>
        (Timed.tick (decide (a ≤ b))).bind fun f => Timed.tick (if f then y else x)

def best (w : E → ℤ) : List (Reply E) → Timed (Reply E)
  | [] => Timed.tick none
  | x::xs => (best w xs).bind fun b => prefer w x b

def finish (w : E → ℤ) (xs : List (Reply E)) := (best w xs).bind emit

variable (I : Input E F)

def Beats (x y : Reply E) :=
  ∀ V, y = some V → ∃ U, x = some U ∧ I.score V ≤ I.score U

omit [Fintype E] [DecidableEq E] in
theorem Beats.refl (x) : Beats I x x := fun _ e => ⟨_,e,le_rfl⟩

omit [Fintype E] [DecidableEq E] in
theorem Beats.none (x) : Beats I x none := fun _ e => nomatch e

omit [Fintype E] [DecidableEq E] in
theorem Beats.trans {I : Input E F} {x y z} (h : Beats I x y) (g : Beats I y z) : Beats I x z := by
  intro V e
  obtain ⟨U,he,hu⟩ := g _ e
  obtain ⟨T,ht,h⟩ := h _ he
  exact ⟨_,ht,hu.trans h⟩

omit [Fintype E] [DecidableEq E] in
theorem Beats.some {U V : Finset E} (h : I.score V ≤ I.score U) :
    Beats I (some U) (some V) := by
  rintro W e
  cases e
  exact ⟨_,rfl,h⟩

theorem prefer_spec (x y : Reply E) :
    let r := prefer I.w x y
    (r.value = x ∨ r.value = y) ∧ Beats I r.value x ∧ Beats I r.value y ∧
    r.cost ≤ 10*Fintype.card E+8 := by
  cases x with
  | none =>
    simp only [prefer,tagged_eq,Timed.tick,Timed.bind]
    exact ⟨.inr trivial,Beats.none I y,Beats.refl I y,by omega⟩
  | some U =>
    cases y with
    | none => exact ⟨.inl rfl,Beats.refl I _,Beats.none I _,by simp [prefer,tagged_eq,Timed.tick,Timed.bind]⟩
    | some V =>
      obtain ⟨a,p⟩ := score_spec I U
      obtain ⟨b,q⟩ := score_spec I V
      by_cases h : I.score U ≤ I.score V
      · simp only [prefer,tagged_eq,Timed.tick,Timed.bind,a,b,h,decide_true,↓reduceIte]
        exact ⟨.inr trivial,Beats.some I h,Beats.refl I _,by omega⟩
      · simp only [prefer,tagged_eq,Timed.tick,Timed.bind,a,b,h,decide_false,Bool.false_eq_true,↓reduceIte]
        exact ⟨.inl trivial,Beats.refl I _,Beats.some I (le_of_not_ge h),by omega⟩

def Wins (xs : List (Reply E)) (o : Reply E) :=
  (o = none ∨ o ∈ xs) ∧ ∀ x ∈ xs, Beats I o x

theorem best_spec (xs : List (Reply E)) :
    Wins I xs (best I.w xs).value ∧
    (best I.w xs).cost ≤ 1 + (10*Fintype.card E+8)*xs.length := by
  induction xs with
  | nil => simp [Wins,best,Timed.tick]
  | cons x xs ih =>
    obtain ⟨a,b,c,d⟩ := prefer_spec I x (best I.w xs).value
    simp only [best,Timed.bind,List.length_cons,Nat.mul_succ]
    refine ⟨⟨?_,?_⟩,by have := ih.2; omega⟩
    · rcases a with a|a
      · exact .inr (List.mem_cons.mpr (.inl a))
      rw [a]
      exact ih.1.1.imp_right (List.mem_cons_of_mem _)
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact b
      exact c.trans (ih.1.2 _ hz)

theorem finish_spec (xs : List (Reply E)) :
    Wins I xs (finish I.w xs).value ∧
    (finish I.w xs).cost ≤ 2*Fintype.card E+4 + (10*Fintype.card E+8)*xs.length := by
  have a := best_spec I xs
  have b := emit_spec (best I.w xs).value
  simp only [finish,Timed.bind,b.1]
  exact ⟨a.1,by have := a.2; have := b.2; omega⟩

variable {I} {xs : List (Reply E)} {o : Reply E}

omit [Fintype E] in
theorem Wins.sound (h : Wins I xs o) (g : ∀ y ∈ xs, I.Sound y) : I.Sound o := by
  rcases h.1 with rfl|e
  · exact fun _ e => nomatch e
  exact g _ e

omit [Fintype E] in
theorem Wins.success (h : Wins I xs o) (g : ∀ y ∈ xs, I.Sound y)
    {y} (hy : y ∈ xs) (hopt : I.Success y) : I.Success o := by
  have hs := h.sound g
  cases y with
  | none =>
    cases o with
    | none => exact hopt
    | some U => exact False.elim (hopt ⟨U,hs U rfl⟩)
  | some U =>
    obtain ⟨V,rfl,he⟩ := h.2 _ hy U rfl
    exact ⟨hs _ rfl,fun Z hz => (hopt.2 Z hz).trans he⟩

end
end Accounting
end Delta
