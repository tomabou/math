import WLMI.Fallback.Solver
import WLMI.Fallback.SolverCost

/-!
# Emitting two-sided certificates

This version of the same augmentation procedure retains the price of
a cardinality cut and the prices immediately before and after the sign
change of a marginal gain.
-/
noncomputable section
namespace WLMI.Cert
open Finset
variable {K : Type} [Field K] {r n : ℕ}
  {S : Pair K r n} {w : Wt n} {p : Prices r} {d : Tree r n}
  {D F : Tab K r n} {l m : ℝ}

def cut (d : Tree r n) : Prices r :=
  (fun u => if d.1 u = none then 1 else 0,
    fun v => if d.2.1 v = none then 0 else 1)

variable [DecidableEq K]

theorem cut_ok (hs : SearchOK S w p d) (hc : cheapest S w p d = none) :
    Dual S (fun _ => 1) (cut d) 0 0 := by
  let x : Wt r := fun u => if d.1 u = none then 1 else 0
  let y : Wt r := fun v => if d.2.1 v = none then 0 else 1
  change Dual S _ (x,y) 0 0
  constructor
  · intro a b f ha
    cases h : d.1 a with
    | none => simp [x,y,h]; split <;> norm_num
    | some t =>
      have hn : d.2.1 b ≠ none := by
        intro hb
        obtain ⟨v,hv',_⟩ := cheapest_le (w := w) (p := p) ha h hb
        rw [hc] at hv'; contradiction
      simp [x,y,h,hn]
  · intro a b f hm
    simp [x,y,hs.same a b f hm]
    split <;> simp
  · constructor
    · intro a; dsimp [x]; split <;> norm_num
    · intro a ha; simp [x,hs.src _ ha]
  · constructor
    · intro b; dsimp [y]; split <;> norm_num
    · intro b hb; simp [y,hs.dst _ hb]

abbrev Response (r n : ℕ) := Prices r ⊕ Plan r n

def advance (S : Pair K r n) (w : Wt n) (p : Prices r) (d : Tree r n) :
    Tree r n ⊕ Response r n :=
  match tick S w p d with
  | .inl d' => .inl d'
  | .inr none => .inr (.inl (cut d))
  | .inr (some pl) => .inr (.inr pl)

def find (S : Pair K r n) (w : Wt n) (p : Prices r) :=
  (loop (advance S w p) (r+1) (initial S.1.2)).getD (.inl p)

def Found (D F : Tab K r n) (S : Pair K r n) (w : Wt n) : Response r n → Prop
  | .inl q => Dual S (fun _ => 1) q 0 0
  | .inr pl => Exit D F S w (some pl)

theorem find_ok (hv : Valid D F S) (hd : Dual S w p l m) :
    Found D F S w (find S w p) := by
  have step : ∀ d, SearchOK S w p d →
      (∀ d', advance S w p d = .inl d' → SearchOK S w p d' ∧ unseen d' < unseen d) ∧
      (∀ y, advance S w p d = .inr y → Found D F S w y) := by
    intro d hs
    unfold advance tick
    cases hc : cheapest S w p d with
    | none =>
      refine ⟨by simp, ?_⟩
      intro y hy
      cases hy
      exact cut_ok hs hc
    | some v =>
      rcases v with ⟨t,b,a,f⟩
      dsimp only
      cases hb : S.2.2 b with
      | none =>
        refine ⟨by simp, ?_⟩
        intro y hy
        cases hy
        obtain ⟨k,hk,hr⟩ := hs.route hv (cheapest_mem hc) hb
        exact ⟨hb, _, _, _, k, rfl, hs.dual hv hd (optimal_edge hc), hs.lift_bound hv hd (optimal_edge hc), hk, hr⟩
      | some g =>
        obtain ⟨u,hu⟩ := hv.back hb
        simp only [locate_ok hv.ba hu]
        refine ⟨?_,by simp⟩
        intro d' h
        cases h
        exact ⟨hs.extend_ok hv hd (optimal_edge hc) ⟨hu,hb⟩, Nat.lt_of_succ_le
          (unseen_extend (cheapest_mem hc).2.1).le⟩
  obtain ⟨y,hy,hx⟩ := loop_total (P := SearchOK S w p) (m := unseen)
    (Q := Found D F S w) (k := r+1) step (search_initial hd) (by simp [initial,unseen])
  rw [find,hy]
  exact hx

def moveTo (S : Pair K r n) (pl : Plan r n) : State K r n :=
  ((loop (move pl.2.1) (r+1) (S,pl.1)).getD S,pl.2.2)

def next (w : Wt n) (x : State K r n) : Prices r ⊕ State K r n :=
  match find x.1 w x.2 with
  | .inl q => .inl q
  | .inr pl => .inr (moveTo x.1 pl)

def Gain (D F : Tab K r n) (w : Wt n) (x y : State K r n) :=
  Valid D F y.1 ∧ (picked y.1.1.2).card = (picked x.1.1.2).card + 1 ∧
  ∃ l' m', Dual x.1 w y.2 l' m' ∧ Dual y.1 w y.2 l' m'

variable {x y : State K r n}

theorem next_ok (h : Good D F w x) :
    match next w x with
    | .inl q => Dual x.1 (fun _ => 1) q 0 0
    | .inr y => Gain D F w x y := by
  obtain ⟨l,m,hd⟩ := h.dual
  have hex := find_ok h.valid hd
  rw [next]
  cases hs : find x.1 w x.2 with
  | inl q =>
    rw [hs] at hex
    exact hex
  | inr pl =>
    rcases pl with ⟨j,pr,p'⟩
    rw [hs] at hex
    obtain ⟨hj,q,l',m',k,hp,hd',hb,hk,ht⟩ := hex
    subst p'
    have ha : Along x.1 w q l' m' j :=
      ⟨hj,hb,hd'.tight,hd'.lx,hd'.ly.1,fun b _ => hd'.ly.2 b⟩
    obtain ⟨S',hs',hv',hd'',hc⟩ := ht.run h.valid ha hk
    simp only [moveTo,hs', Option.getD_some]
    exact ⟨hv',hc,l',m',hd',hd''⟩

omit [DecidableEq K] in
theorem gain_eq (hx : Valid D F x.1) (hy : Valid D F y.1)
    (hc : (picked y.1.1.2).card = (picked x.1.1.2).card + 1)
    (ha : Dual x.1 w y.2 l m) (hb : Dual y.1 w y.2 l m) :
    total y.1.1.2 w = total x.1.1.2 w + (l+m) := by
  rw [hy.ba.total,hx.ba.total]
  change wt w _ = wt w _ + _
  rw [ha.attained hx,hb.attained hy,hc,Nat.cast_add,Nat.cast_one]
  ring

end WLMI.Cert
end

/-! # Certifying all three objectives -/
noncomputable section
namespace WLMI.Cert
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {w : Wt n}
  {x y : State K r n}

abbrev Saved (K : Type) (r n : ℕ) := State K r n × Option (Prices r)
abbrev Trace (K : Type) (r n : ℕ) := State K r n × Saved K r n
abbrev ProofData (K : Type) (r n : ℕ) := Trace K r n × Prices r

structure Invariant (D F : Tab K r n) (w : Wt n) (z : Trace K r n) : Prop where
  good : Good D F w z.1
  valid : Valid D F z.2.1.1
  lower : ∃ l m, Dual z.2.1.1 w z.2.1.2 l m ∧ 0 ≤ l+m
  higher : match z.2.2 with
    | none => z.2.1 = z.1
    | some p => ∃ l m, Dual z.2.1.1 w p l m ∧ l+m ≤ 0

structure Complete (D F : Tab K r n) (w : Wt n) (z : ProofData K r n) : Prop where
  inv : Invariant D F w z.1
  card : Dual z.1.1.1 (fun _ => 1) z.2 0 0

def init (D F : Tab K r n) (w : Wt n) : Trace K r n :=
  let x := start D F w
  (x,x,none)

theorem peak_nonneg (w : Wt n) : 0 ≤ peak w := by
  unfold peak
  generalize List.finRange n = xs
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih => exact ih.trans (le_max_right _ _)

theorem init_ok : Invariant D F w (init D F w) := by
  have h := start_ok (D := D) (F := F) (w := w)
  refine ⟨h,h.valid,⟨peak w,0,?_,by simpa using peak_nonneg w⟩,rfl⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro i j e _; simpa [init,start] using peak_ge w e
  · simp [init,Matched,start,vacant]
  · simp [FloorAt,init,start]
  · simp [FloorAt,init,start]

def save (w : Wt n) (s : Saved K r n) (y : State K r n) : Saved K r n :=
  if s.2 = none then
    if total s.1.1.1.2 w ≤ total y.1.1.2 w then (y, none) else (s.1,some y.2)
  else s

theorem progress {z : Trace K r n} (h : Invariant D F w z) (hy : Gain D F w z.1 y) :
    Invariant D F w (y,save w z.2 y) := by
  obtain ⟨hv,hc,l,m,ha,hb⟩ := hy
  have gy : Good D F w y := ⟨hv,l,m,hb⟩
  have he := gain_eq h.good.valid hv hc ha hb
  have hi := h.higher
  unfold save
  cases ho : z.2.2 with
  | none =>
    rw [ho] at hi
    change z.2.1 = z.1 at hi
    simp only [ite_true,hi]
    split
    · rename_i hs
      exact ⟨gy,hv,⟨l,m,hb,by linarith⟩,rfl⟩
    · rename_i hs
      have hl := h.lower
      rw [hi] at hl
      exact ⟨gy,h.good.valid,hl,l,m,ha,by linarith⟩
  | some q =>
    simp only [reduceCtorEq,ite_false]
    refine ⟨gy,h.valid,h.lower,?_⟩
    simpa only [ho] using hi

def answer (z : ProofData K r n) : Output r n :=
  finish z.1.1.1.1.2 z.1.2.1.1.1.2

theorem Complete.correct {z : ProofData K r n} (h : Complete D F w z) :
    Correct (D,F,w) (answer z) := by
  have gv := h.inv.good.valid
  have hv := h.inv.valid
  have hmax : Largest D F w (picked z.1.1.1.1.2) :=
    ⟨h.inv.good.best, fun t ht => h.card.max_card gv ht⟩
  refine ⟨finish_basis gv.ba hmax,hmax,hv.common,?_⟩
  intro t ht
  change wt w t ≤ wt w (picked z.1.2.1.1.1.2)
  rcases le_or_gt t.card (picked z.1.2.1.1.1.2).card with hs|hs
  · obtain ⟨l,m,hd,hp⟩ := h.inv.lower
    rw [hd.attained hv]
    exact (hd.upper (hv.transport ht)).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hp) _)
  · have hh := h.inv.higher
    cases ho : z.1.2.2 with
    | none =>
      rw [ho] at hh
      change z.1.2.1 = z.1.1 at hh
      rw [hh] at hs
      exact (not_le.mpr hs (hmax.2 t ht)).elim
    | some p =>
      rw [ho] at hh
      obtain ⟨l,m,hd,hp⟩ := hh
      rw [hd.attained hv]
      exact (hd.upper (hv.transport ht)).trans (add_le_add_right
        (mul_le_mul_of_nonpos_right (by exact_mod_cast hs.le) hp) _)

variable [DecidableEq K]

def step (w : Wt n) (z : Trace K r n) : Trace K r n ⊕ ProofData K r n :=
  match next w z.1 with
  | .inl q => .inr (z,q)
  | .inr y => .inl (y,save w z.2 y)

def generate (p : Input K r n) : ProofData K r n :=
  let z := init p.1 p.2.1 p.2.2
  (loop (step p.2.2) (r+1) z).getD (z,z.1.2)

theorem generated (p : Input K r n) : Complete p.1 p.2.1 p.2.2 (generate p) := by
  rcases p with ⟨D,F,w⟩
  let a (x : Trace K r n) := r - (picked x.1.1.1.2).card
  suffices ∃ z, loop (step w) (r+1) (init D F w) = some z ∧ Complete D F w z by
    obtain ⟨z,hz,h⟩ := this
    simpa only [generate,hz,Option.getD_some] using h
  apply loop_total (P := Invariant D F w) (m := a) _ init_ok (by dsimp [a]; omega)
  intro z h
  have hy := next_ok h.good
  unfold step
  cases he : next w z.1 with
  | inl q =>
    rw [he] at hy
    refine ⟨by simp,?_⟩
    intro z' hz'; cases hz'; exact ⟨h,hy⟩
  | inr y =>
    rw [he] at hy
    change Gain D F w z.1 y at hy
    refine ⟨?_,by simp⟩
    intro z' hz'; cases hz'
    refine ⟨progress h hy,?_⟩
    have := hy.1.common.1.card_le
    have := hy.2.1
    dsimp only [a]
    omega

end WLMI.Cert
end

/-! # Generating all certificates costs O((n+1)(r+1)³) -/
noncomputable section
namespace WLMI.Cert
open Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {r n : ℕ}

def cutCode : Build K (@cut r n) (10+r*80) := by
  apply limit
  · unfold cut
    apply pair <;> apply table <;> scalar <;> exact atom .one
  · norm_num; omega

def advanceCode : Build K (fun z : SearchIn K r n => advance z.1 z.2.1 z.2.2.1 z.2.2.2)
    (2300*(n+1)*(r+1)) := by
  apply limit
  · refine' (casesS (K := K) (p := fun z : SearchIn K r n => tick z.1 z.2.1 z.2.2.1 z.2.2.2)
      (f := fun _ d => (Sum.inl d : Tree r n ⊕ Response r n))
      (g := fun z q => match q with
        | none => .inr (.inl (cut z.2.2.2))
        | Option.some pl => .inr (.inr pl))
      tickCode _ _).equal _
    rotate_left 2
    · scalar
    · refine' (casesO (K := K) (p := fun z : SearchIn K r n × Option (Plan r n) => z.2)
        (f := fun z => (Sum.inr (.inl (cut z.1.2.2.2)) : Tree r n ⊕ Response r n))
        (g := fun _ pl => .inr (.inr pl)) _ _ _).equal _
      rotate_left 3
      · scalar
      · apply right; apply left
        apply Build.seq (q := cutCode)
          (f := fun z : SearchIn K r n × Option (Plan r n) => z.1.2.2.2)
        scalar
      · scalar
      · rintro ⟨z,q⟩; cases q <;> rfl
    · intro z; unfold advance
      cases tick z.1 z.2.1 z.2.2.1 z.2.2.2 with
      | inl d => rfl
      | inr q => cases q <;> rfl
  · rw [max_eq_right (by omega), max_eq_left (by omega)]
    ring_nf; omega

def findCode : Build K (fun z : FindIn K r n => find z.1 z.2.1 z.2.2)
    (2400*(n+1)*(r+1)^2) := by
  apply limit
  · unfold find
    apply getD
    · apply bounded
      · apply Build.seq (q := initCode) (f := fun z : FindIn K r n => z.1.1.2)
        scalar
      · apply Build.seq (q := advanceCode) (f := fun z : FindIn K r n × Tree r n =>
          (z.1.1,z.1.2.1,z.1.2.2,z.2))
        scalar
    · scalar
  · norm_num; ring_nf; omega

def moveToCode : Build K (fun z : AugIn K r n × Plan r n => moveTo z.1.2.1 z.2)
    (2000*(n+1)*(r+1)^2) := by
  apply limit
  · unfold moveTo
    apply pair
    · apply getD
      · apply bounded
        · scalar
        · apply Build.seq (q := moveCode)
            (f := fun z : (AugIn K r n × Plan r n) × Pair K r n × Fin r => (z.1.2.2.1,z.2))
          scalar
      · scalar
    · scalar
  · norm_num; ring_nf; omega

def nextCode : Build K (fun z : AugIn K r n => next z.1 z.2) (4500*(n+1)*(r+1)^2) := by
  apply limit
  · refine' (casesS (K := K) (p := fun z : AugIn K r n => find z.2.1 z.1 z.2.2)
      (f := fun _ q => (Sum.inl q : Prices r ⊕ State K r n))
      (g := fun z pl => .inr (moveTo z.2.1 pl)) _ _ _).equal _
    rotate_left 3
    · apply Build.seq (q := findCode) (f := fun z : AugIn K r n => (z.2.1,z.1,z.2.2)); scalar
    · scalar
    · exact right moveToCode
    · intro z; unfold next; cases find z.2.1 z.1 z.2.2 <;> rfl
  · rw [max_eq_right (by ring_nf; omega)]
    ring_nf; omega

abbrev Saving (K : Type) (r n : ℕ) := Wt n × Saved K r n × State K r n
def saveCode : Build K (fun z : Saving K r n => save z.1 z.2.1 z.2.2) (180+r*200) := by
  apply limit
  · unfold save
    apply Build.cond
    · scalar
    · apply Build.cond
      · apply rle
        · apply Build.seq (q := totalCode) (f := fun z : Saving K r n => (z.2.1.1.1.1.2,z.1)); scalar
        · apply Build.seq (q := totalCode) (f := fun z : Saving K r n => (z.2.2.1.1.2,z.1)); scalar
      · scalar
      · scalar
    · scalar
  · norm_num; omega

abbrev StepIn (K : Type) (r n : ℕ) := Wt n × Trace K r n
def stepCode : Build K (fun z : StepIn K r n => step z.1 z.2) (5000*(n+1)*(r+1)^2) := by
  apply limit
  · refine' (casesS (K := K) (p := fun z : StepIn K r n => next z.1 z.2.1)
      (f := fun z q => (Sum.inr (z.2,q) : Trace K r n ⊕ ProofData K r n))
      (g := fun z y => .inl (y, save z.1 z.2.2 y)) _ _ _).equal _
    rotate_left 3
    · apply Build.seq (q := nextCode) (f := fun z : StepIn K r n => (z.1,z.2.1)); scalar
    · scalar
    · apply left; apply pair
      · scalar
      · apply Build.seq (q := saveCode)
          (f := fun z : StepIn K r n × State K r n => (z.1.1,z.1.2.2,z.2)); scalar
    · intro z; unfold step; cases next z.1 z.2.1 <;> rfl
  · rw [max_eq_right (by omega)]; ring_nf; omega

def generateCode : Build K (fun p : Input K r n => generate p) (6000*(n+1)*(r+1)^3) := by
  let initialCode : Build K (fun p : Input K r n => init p.1 p.2.1 p.2.2)
      (120+100*n+60*r) := by
    apply limit
    · exact pair startCode (pair startCode (atom .nil))
    · omega
  apply limit
  · dsimp only [generate]
    apply getD
    · apply bounded
      · exact initialCode
      · apply Build.seq (q := stepCode)
          (f := fun z : Input K r n × Trace K r n => (z.1.2.2,z.2)); scalar
    · exact pair initialCode initialCode.proj₁.proj₂
  · rw [max_eq_left (by omega)]
    ring_nf; omega

end WLMI.Cert
end
