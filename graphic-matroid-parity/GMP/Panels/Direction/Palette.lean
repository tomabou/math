import GMP.Four.Color
import GMP.Panels.Short
import GMP.Panels.Quad

/-!
# True colors of live positions

The name of a mixed support retains both its level and the entire
set of its live predecessors. No color is ever computed at run time.
Over the binary field, two live rows at a common level have distinct
colors exactly when they admit a nonsingular descent.
-/

namespace GMP.Panels.Direction

open GMP.Four GMP.Panels.Short UMP.Root
open scoped Classical

variable {n d j : ℕ} {B : Board (Fin n)} {x y u v : Fin n}

/-- Distinct source labels, or the first support at which colors mix. -/
abbrev Name (n : ℕ) := Fin n ⊕ (ℕ × (Fin n → Prop))

def age : Name n → ℕ
  | .inl _ => 0
  | .inr p => p.1+1

def Single (f : Fin n → Name n) (s : Fin n → Prop) :=
  ∃ i, s i ∧ Mono f s (f i)

noncomputable def stamp (f : Fin n → Name n) (d : ℕ) (s : Fin n → Prop) : Name n :=
  if a : Single f s then f (Classical.choose a) else .inr (d,s)

variable {s t : Fin n → Prop} {f g : Fin n → Name n} {a : Name n}

theorem stamp_mono (hs : Has s) (mono : Mono f s a) : stamp f d s = a := by
  obtain ⟨i,si⟩ := hs
  have h : Single f s := ⟨i,si,by rw [mono i si]; exact mono⟩
  rw [stamp,dite_eq_left h]
  exact mono _ (Classical.choose_spec h).1

theorem stamp_of_single (h : Single f s) : Mono f s (stamp f d s) := by
  rw [stamp,dite_eq_left h]
  exact (Classical.choose_spec h).2

theorem stamp_bound (l : ∀ i, s i → age (f i) ≤ d) : age (stamp f d s) ≤ d+1 := by
  rw [stamp]
  split
  · next h => exact Nat.le_succ_of_le (l _ (Classical.choose_spec h).1)
  exact le_rfl

theorem stamp_congr (h : ∀ i, s i → f i = g i) : stamp f d s = stamp g d s := by
  by_cases sf : Single f s
  · have hs : Has s := ⟨_,sf.choose_spec.1⟩
    exact (stamp_mono hs (fun i si => (h i si).symm.trans (stamp_of_single sf i si))).symm
  by_cases sg : Single g s
  · have hs : Has s := ⟨_,sg.choose_spec.1⟩
    exact stamp_mono hs (fun i si => (h i si).trans (stamp_of_single sg i si))
  rw [stamp,dite_eq_right sf,stamp,dite_eq_right sg]

theorem stamp_shared (ls : ∀ i, s i → age (f i) ≤ d)
    (lt : ∀ i, t i → age (f i) ≤ d) (left : stamp f d s = a) (right : stamp f d t = a) :
    s = t ∨ Mono f s a ∧ Mono f t a := by
  by_cases hs : Single f s
  · by_cases ht : Single f t
    · exact .inr ⟨left ▸ stamp_of_single hs,right ▸ stamp_of_single ht⟩
    have m := stamp_of_single (d:=d) hs
    have l := ls _ hs.choose_spec.1
    rw [m _ hs.choose_spec.1,left,← right,stamp,dite_eq_right ht,age] at l
    omega
  rw [stamp,dite_eq_right hs] at left
  by_cases ht : Single f t
  · have m := stamp_of_single (d:=d) ht
    have l := lt _ ht.choose_spec.1
    rw [m _ ht.choose_spec.1,right,← left,age] at l
    omega
  rw [stamp,dite_eq_right ht] at right
  exact .inl (congrArg Prod.snd (Sum.inr.inj (left.trans right.symm)))
end GMP.Panels.Direction

namespace GMP.Panels.Direction

open GMP.Four GMP.Panels.Short UMP.Root
open scoped Classical

variable {n d j : ℕ} {B : Board (Fin n)} {x y u v : Fin n}

/-- Actual support, before any pruning performed during the search. -/
def incoming (B : Board (Fin n)) (x y : Fin n) := Vital B y ∧ B.A x y ≠ 0

noncomputable def layer (B : Board (Fin n)) : ℕ → Fin n → Name n
  | 0 => Sum.inl
  | d+1 => fun x => stamp (layer B d) d (incoming B x)

noncomputable def gamma (B : Board (Fin n)) (x : Fin n) : Name n := layer B (B.level x) x

noncomputable def chi (B : Board (Fin n)) := stamp (gamma B)

theorem chi_mono {s : Fin n → Prop} {a : Name n} (hs : Has s)
    (m : Mono (gamma B) s a) : chi B d s = a := stamp_mono hs m

theorem layer_bound (B : Board (Fin n)) (j : ℕ) (x : Fin n) : age (layer B j x) ≤ j := by
  induction j generalizing x with
  | zero => exact le_rfl
  | succ d ih => exact stamp_bound (fun i _ => ih i)

theorem gamma_bound (B : Board (Fin n)) (x : Fin n) : age (gamma B x) ≤ B.level x :=
  layer_bound B _ x

theorem gamma_zero (hx : B.level x = 0) : gamma B x = .inl x := by
  rw [gamma,hx,layer]

theorem incoming_level (hx : B.level x = d+1) (a : incoming B x y) : B.level y = d :=
  Nat.succ.inj ((B.adjacent _ _ a.2).symm.trans hx)

theorem gamma_step (hx : B.level x = d+1) :
    gamma B x = chi B d (incoming B x) := by
  rw [gamma,hx,layer]
  exact stamp_congr fun i m => by rw [gamma,incoming_level hx m]

theorem incoming_has (live : Vital B x) (hx : B.level x = d+1) :
    Has (incoming B x) := by
  cases live with
  | leaf z _ => omega
  | up contact tail => exact ⟨_,tail,contact⟩

theorem parent_color (hx : B.level x = d+1) (live : Vital B x) {a : Name n}
    (same : ∀ i, incoming B x i → gamma B i = a) : gamma B x = a :=
  (gamma_step hx).trans (chi_mono (incoming_has live hx) same)

theorem inherits (hx : B.A x y ≠ 0) (live : Vital B y)
    (alone : ∀ i, incoming B x i → i = y) :
    gamma B x = gamma B y :=
  parent_color (B.adjacent _ _ hx) (.up hx live) fun i e => congrArg _ (alone i e)

theorem together (hx : B.level x = d+1) (hy : B.level y = d+1)
    (same : gamma B x = gamma B y) :
    incoming B x = incoming B y ∨
      Mono (gamma B) (incoming B x) (gamma B x) ∧
      Mono (gamma B) (incoming B y) (gamma B x) := by
  exact stamp_shared
    (fun i m => (gamma_bound B i).trans (incoming_level hx m).le)
    (fun i m => (gamma_bound B i).trans (incoming_level hy m).le)
    (gamma_step hx).symm ((gamma_step hy).symm.trans same.symm)
end GMP.Panels.Direction

namespace GMP.Panels.Direction

open GMP.Four GMP.Panels.Short UMP.Root
open scoped Classical

variable {n d j : ℕ} {B : Board (Fin n)} {x y u v : Fin n}

theorem bit_support : ∀ a b : Bit, (a ≠ 0 ↔ b ≠ 0) → a = b := by decide

theorem incoming_equal (h : incoming B x = incoming B y) (e : Vital B u) :
    B.A x u = B.A y u := by
  apply bit_support
  have t : incoming B x u ↔ incoming B y u := by rw [h]
  simpa only [incoming,e,true_and] using t

theorem separated (ok : B.Possible x y) : gamma B x ≠ gamma B y := by
  obtain ⟨xs,q⟩ := ok
  induction q with
  | leaf l r _ _ diff =>
    rw [gamma_zero l,gamma_zero r]
    exact fun e => diff (Sum.inl.inj e)
  | @up x y u v xs g tail ih =>
    intro h
    have eq := Board.Possible.level (B:=B) (i:=x) (j:=y) ⟨_,.up g tail⟩
    have level := Board.row_level eq g.left
    have hy := eq.symm.trans level
    obtain ⟨l,r⟩ := Vital.of_route tail
    rcases together level hy h with same|⟨m₁,m₂⟩
    · exact g (by rw [incoming_equal same l,incoming_equal same r,mul_comm])
    have left := g.left.elim (fun a => m₁ u ⟨l,a⟩) (fun a => m₂ u ⟨l,a⟩)
    have right := g.flip.left.elim (fun a => m₁ v ⟨r,a⟩) (fun a => m₂ v ⟨r,a⟩)
    exact ih (left.trans right.symm)

theorem cross_at (a : incoming B x u) (b : incoming B y v)
    (left : ¬ incoming B y u) : Cross (B.A x) (B.A y) u v := by
  have zero : B.A y u = 0 := not_not.mp (fun c => left ⟨a.1,c⟩)
  unfold UMP.Root.Cross
  rw [zero,mul_zero]
  exact mul_ne_zero a.2 b.2

def Complete (B : Board (Fin n)) (d : ℕ) :=
  ∀ {x y}, B.level x = d → B.level y = d → Vital B x → Vital B y →
    gamma B x ≠ gamma B y → B.Possible x y

theorem lost_witness (lower : Complete B d) (hx : B.level x = d+1)
    (hy : B.level y = d+1) (no : ¬ B.Possible x y)
    (a : incoming B x u) (absent : ¬ incoming B y u) (b : incoming B y v) :
    gamma B v = gamma B u := by
  by_contra ne
  exact no (.up (cross_at a b absent)
    (lower (incoming_level hx a) (incoming_level hy b) a.1 b.1 (Ne.symm ne)))

theorem from_difference (lower : Complete B d) (hx : B.level x = d+1)
    (hy : B.level y = d+1) (live : Vital B y) (no : ¬ B.Possible x y)
    (a : incoming B x u) (absent : ¬ incoming B y u) :
    gamma B x = gamma B y := by
  have f : Mono (gamma B) (incoming B y) (gamma B u) :=
    fun _ b => lost_witness lower hx hy no a absent b
  have g : Mono (gamma B) (incoming B x) (gamma B u) := by
    intro i g
    by_cases b : incoming B y i
    · exact f i b
    obtain ⟨v,w⟩ := incoming_has live hy
    exact (lost_witness lower hx hy no g b w).symm.trans (f v w)
  exact (parent_color hx (.up a.2 a.1) g).trans (parent_color hy live f).symm
end GMP.Panels.Direction

namespace GMP.Panels.Direction

open GMP.Four GMP.Panels.Short UMP.Root
open scoped Classical

variable {n d j : ℕ} {B : Board (Fin n)} {x y u v : Fin n}

theorem live_root (live : Vital B x) (zero : B.level x = 0) : B.source x = true := by
  cases live with
  | leaf _ active => exact active
  | up contact _ =>
    have := B.adjacent _ _ contact
    omega

theorem complete (B : Board (Fin n)) (d : ℕ) : Complete B d := by
  induction d with
  | zero =>
    intro x y l r a b ne
    exact ⟨[],.leaf l r (live_root a l) (live_root b r) (fun eq => ne (congrArg _ eq))⟩
  | succ d ih =>
    intro x y l r a b ne
    by_contra no
    have same : incoming B x = incoming B y := by
      funext i
      apply propext
      constructor
      · intro si
        exact not_not.mp (fun t => ne (from_difference ih l r b no si t))
      intro ti
      exact not_not.mp (fun s =>
        ne (from_difference ih r l a (fun z => no z.swap) ti s).symm)
    exact ne (by rw [gamma_step l,gamma_step r,same])

theorem possible_iff (eqn : B.level x = B.level y) :
    B.Possible x y ↔ Vital B x ∧ Vital B y ∧ gamma B x ≠ gamma B y := by
  constructor
  · intro p
    obtain ⟨a,b⟩ := Vital.of_route p.choose_spec
    exact ⟨a,b,separated p⟩
  exact fun h => complete B _ eqn rfl h.1 h.2.1 h.2.2

theorem dependent (eqn : B.level x = B.level y) (a : Vital B x) (b : Vital B y) :
    ¬ B.Possible x y ↔ gamma B x = gamma B y := by simp [possible_iff eqn,a,b]

variable {I : Type} {w : I → Fin n} {s t : I → Prop} {a : Name n}

def pushed (w : I → Fin n) (s : I → Prop) (i : Fin n) := ∃ x, s x ∧ w x = i

noncomputable def palette (B : Board (Fin n)) (w : I → Fin n) : Palette I (Name n) where
  level i := B.level (w i)
  color i := gamma B (w i)
  name d s := chi B d (pushed w s)
  mono := by
    rintro s c i ⟨x,hx⟩ h
    refine chi_mono ⟨w x,x,hx,rfl⟩ ?_
    rintro _ ⟨y,hy,rfl⟩
    exact h y hy

theorem common_head (m : Mono (palette B w).color s a)
    (p : Mono (palette B w).color t a) (both : ∃ i, s i ∧ t i) :
    Heads (palette B w) d s t a := by
  obtain ⟨i,b,g⟩ := both
  exact ⟨⟨i,b,g⟩,(palette B w).mono ⟨_,b⟩ m,(palette B w).mono ⟨_,g⟩ p,.inr ⟨m,p⟩⟩

theorem same_head (hs : Has s)
    (name : chi B d (pushed w s) = a) : Heads (palette B w) d s s a := by
  obtain ⟨i,u⟩ := hs
  exact ⟨⟨i,u,u⟩,name,name,.inl rfl⟩
end GMP.Panels.Direction
