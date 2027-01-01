import WLMI.Flow.FlowCount
import WLMI.Language.StackCost

/-! # Traces of single-token readers

Times refer to a sequence of actual calls. A reader returns one token
and its residual state, whose type can itself contain upstream readers.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flow
open Function Finset
variable {V : Type} [DecidableEq V]
  {G : V → List V} {S A B C D H L : Finset V}
  {p q u w y z : List (Tok V)}
  {i j k : V}

  {h b d t : ℕ} {e : Tok V}
open List

variable {X Y Z : Type}
abbrev Step (X Y : Type) := X → (Y × X) × ℕ

def spent (f : Step X Y) (s : X) : ℕ → ℕ
  | 0 => 0
  | n+1 => (f s).2 + spent f (f s).1.2 n

inductive Plays (f : Step X Y) : X → List Y → Prop
  | nil (s) : Plays f s []
  | cons {s p} (k : Plays f (f s).1.2 p) : Plays f s ((f s).1.1 :: p)

variable {r : List Y} {f : Step X Y} {s : X}
theorem Plays.start {e : Y} (k : Plays f s (e :: r)) :
    (f s).1.1 = e ∧ Plays f (f s).1.2 r := by cases k; exact ⟨rfl,by assumption⟩

theorem Plays.push {e : Y} {s' : X} (g : (f s).1 = (e,s')) (k : Plays f s' r) :
    Plays f s (e::r) := by
  have he : (f s).1.1 = e := congrArg Prod.fst g
  have hs : (f s).1.2 = s' := congrArg Prod.snd g
  subst s'; subst e; exact .cons k

theorem Ahead.more {e' : Tok V} (he : ∀ d ≥ h, 5+d ≤ e.1 ↔ 5+d ≤ e'.1)
    (a : Ahead h p q) (f : q = [] → p = []) : Ahead h (e::p) (e'::q) := by
  intro d hd
  by_cases k : p = []
  · subst p; exact Nat.zero_le _
  simp only [prior_cons k,prior_cons (mt f k),he d hd]
  exact Nat.add_le_add_left (a d hd) _

theorem Ahead.after (a : Ahead h p q) (e : Tok V) : Ahead h p (e::q) := by
  intro d hd
  by_cases k : q = []
  · subst q; exact a d hd
  rw [prior_cons k]; exact (a d hd).trans (Nat.le_add_left ..)

theorem Puff.extra (a : Puff h p q) (f : e.1 < 5+h) : Puff h p (e::q) := by
  refine ⟨a.length.trans (Nat.le_succ _),fun S => ?_,fun u hu => ?_⟩
  · rw [vol_cons]; exact (a.full S).trans (Nat.le_add_left ..)
  cases u with
  | nil => exact ⟨[],nil_prefix,fun _ _ => rfl,fun _ => le_rfl⟩
  | cons v u =>
    obtain ⟨rfl,hu1⟩ := cons_prefix_cons.mp hu
    obtain ⟨w,hw,gw,lw⟩ := a.cut u hu1
    refine ⟨w,hw,fun d hd => ?_,fun S => ?_⟩
    · rw [gw d hd,bar_cons,ite_eq_right (by omega),zero_add]
    · rw [vol_cons]; exact (lw S).trans (Nat.le_add_left ..)

theorem Puff.more {e' : Tok V} (a : Puff h p q)
    (he : ∀ d ≥ h, 5+d ≤ e.1 ↔ 5+d ≤ e'.1)
    (hv : ∀ T : Finset V, localAt T e → localAt T e') :
    Puff h (e::p) (e'::q) := by
  have c : ∀ (x y : List (Tok V)) (T : Finset V), vol T x ≤ vol T y →
      vol T (e::x) ≤ vol T (e'::y) := by
    intro x y T g
    rw [vol_cons,vol_cons]; apply Nat.add_le_add _ g
    by_cases hh : localAt T e
    · rw [ite_eq_left hh,ite_eq_left (hv T hh)]
    · rw [ite_eq_right hh]; exact Nat.zero_le _
  refine ⟨Nat.succ_le_succ a.length,fun T => c _ _ _ (a.full T),fun u hu => ?_⟩
  cases u with
  | nil => exact ⟨[],nil_prefix,fun _ _ => rfl,fun _ => le_rfl⟩
  | cons v u =>
    obtain ⟨rfl,hu1⟩ := cons_prefix_cons.mp hu
    obtain ⟨w,hw,gw,lw⟩ := a.cut u hu1
    refine ⟨e::w,cons_prefix_cons.mpr ⟨rfl,hw⟩,fun d hd => ?_,fun S => c _ _ _ (lw S)⟩
    simp only [bar_cons,he _ hd,gw _ hd]

theorem Puff.same (a : Puff h p q) (e : Tok V) : Puff h (e::p) (e::q) :=
  a.more (fun _ _ => Iff.rfl) (fun _ => id)

/-- A prefix comparison, with an explicit allowance computed on the
requested prefix. Empty demand never pulls anything upstream. -/
def Pays (h : ℕ) (p q : List (Tok V)) (f g : ℕ → ℕ)
    (allow : List (Tok V) → ℕ) (held : List (Tok V) := []) :=
  ∀ y, y <+: q → ∃ x, x <+: p ∧ (y = [] → x = []) ∧ Ahead h x y ∧
    (∀ T, vol T held + vol T x ≤ vol T y + 1) ∧
    g y.length ≤ f x.length + allow y

variable {R E : ℕ}
def localBill (S : Finset V) (R E : ℕ) (p : List (Tok V)) :=
  R * vol S p + E * p.length

theorem pays_nil {g : Step Z (Tok V)} {z : Z} {a : List (Tok V) → ℕ} :
    Pays h p [] (spent f s) (spent g z) a := by
  intro y hy
  obtain rfl := prefix_nil.mp hy
  exact ⟨[],nil_prefix,fun _ => rfl,Ahead.refl h [],by simp,Nat.zero_le _⟩

theorem pays_more {g : Step Z (Tok V)} {z : Z} {e' : Tok V} {x : X} {z' : Z} {a₀ a₁ : List (Tok V)}
    (a : Pays h p q (spent f x) (spent g z') (localBill S R E) a₁)
    (hx : (f s).1.2 = x) (hz : (g z).1.2 = z')
    (he : ∀ d ≥ h, 5+d ≤ e.1 ↔ 5+d ≤ e'.1)
    (tiny : ∀ T, vol T a₀ ≤ 1)
    (flow : ∀ T, vol T a₀ + vol T [e] ≤ vol T a₁ + vol T [e'])
    (w : (g z).2 ≤ (f s).2 + (if localAt S e' then R else 0) + E) :
    Pays h (e::p) (e'::q) (spent f s) (spent g z) (localBill S R E) a₀ := by
  intro v hv
  cases v with
  | nil => exact ⟨[],nil_prefix,fun _ => rfl,Ahead.refl h [],by simpa using tiny,Nat.zero_le _⟩
  | cons v u =>
    obtain ⟨rfl,hv1⟩ := cons_prefix_cons.mp hv
    obtain ⟨w',hw,k,j,m,l⟩ := a u hv1
    refine ⟨e::w',cons_prefix_cons.mpr ⟨rfl,hw⟩,by simp,j.more he k,?_,?_⟩
    · intro T; specialize flow T; specialize m T
      simp only [vol_cons,vol_nil] at flow ⊢; omega
    simp only [length_cons,spent,hx,hz,localBill,vol_cons,Nat.mul_add,Nat.mul_succ] at l ⊢
    split_ifs at w ⊢ <;> simp only [mul_one,mul_zero] <;> omega

theorem pays_extra {g : Step Z (Tok V)} {z z' : Z} {a₀ a₁ : List (Tok V)}
    (a : Pays h p q (spent f s) (spent g z') (localBill S R E) a₁)
    (hz : (g z).1.2 = z')
    (tiny : ∀ T, vol T a₀ ≤ 1)
    (flow : ∀ T, vol T a₀ ≤ vol T a₁ + vol T [e])
    (w : (g z).2 ≤ (if localAt S e then R else 0) + E) :
    Pays h p (e::q) (spent f s) (spent g z) (localBill S R E) a₀ := by
  intro v hv
  cases v with
  | nil => exact ⟨[],nil_prefix,fun _ => rfl,Ahead.refl h [],by simpa using tiny,Nat.zero_le _⟩
  | cons v u =>
    obtain ⟨rfl,hv1⟩ := cons_prefix_cons.mp hv
    obtain ⟨w',hw,k,j,m,l⟩ := a u hv1
    refine ⟨w',hw,by simp,j.after _,?_,?_⟩
    · intro T; specialize flow T; specialize m T
      simp only [vol_cons,vol_nil] at flow ⊢; omega
    simp only [length_cons,spent,hz,localBill,vol_cons,Nat.mul_add,Nat.mul_succ] at l ⊢
    split_ifs at w ⊢ <;> simp only [mul_one,mul_zero] <;> omega

end WLMI.Flow
end

/-! # A gate after the crossing enumerator

Old internal barriers are deactivated. Each group of b local tokens
creates a new barrier. External barriers pass through unaltered.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flow
open Function Finset
variable {V : Type} [DecidableEq V]
  {G : V → List V} {S A B C D H L : Finset V}
  {p q u w y z : List (Tok V)}
  {i j k : V}

  {h b d t : ℕ} {e : Tok V}
open List

def mark (h : ℕ) (i : V) : Tok V := edge i (h+1)
def mute (h : ℕ) (e : Tok V) : Tok V := if 5 ≤ e.1 ∧ e.1 ≤ 5+h then (4,e.2) else e
def bump (S : Finset V) (t : ℕ) (e : Tok V) := t + if localAt S e then 1 else 0

theorem mute_local (h : ℕ) (e : Tok V) (S : Finset V) :
    localAt S (mute h e) ↔ localAt S e := by
  unfold mute localAt; split
  · next he => simp [show ¬ e.1 < 4 by omega]
  · rfl

theorem mute_bar (k : h+1 ≤ d) (e : Tok V) : 5+d ≤ e.1 ↔ 5+d ≤ (mute h e).1 := by
  unfold mute; split
  · dsimp only; omega
  · rfl

theorem mute_same (h : ℕ) (e : Tok V) :
    5+h ≤ (mute h e).1 ↔ 5+(h+1) ≤ (mute h e).1 := by
  unfold mute; split <;> omega

theorem mark_tag (h : ℕ) (i : V) : (mark h i).1 = 5+h := by
  simp only [mark,edge]; omega

theorem mark_inactive (h : ℕ) (i : V) (S : Finset V) : ¬localAt S (mark h i) :=
  fun k => by have := k.1; rw [mark_tag] at this; omega

inductive Gated (S : Finset V) (h b : ℕ) (i : V) :
    ℕ → List (Tok V) → List (Tok V) → Prop
  | nil {t : ℕ} (ht : t ≤ b) : Gated S h b i t [] []
  | pass {t : ℕ} {e : Tok V} {p q : List (Tok V)} (ht : t < b) (g : Gated S h b i (bump S t e) p q) :
      Gated S h b i t (e :: p) (mute h e :: q)
  | add {p q : List (Tok V)} (g : Gated S h b i 0 p q) : Gated S h b i b p (mark h i :: q)

theorem Gated.exists (i : V) (S : Finset V) (h : ℕ) (hb : 0 < b) (t : ℕ) (ht : t ≤ b)
    (p : List (Tok V)) : ∃ q, Gated S h b i t p q := by
  induction p generalizing t with
  | nil => exact ⟨[],.nil ht⟩
  | cons e p ih =>
    have a (j : ℕ) (hj : j < b) : ∃ q, Gated S h b i j (e::p) q := by
      obtain ⟨q,hq⟩ := ih (bump S j e) (by unfold bump; split <;> omega)
      exact ⟨_,.pass hj hq⟩
    rcases ht.eq_or_lt with rfl|lt
    · obtain ⟨_,k⟩ := a _ hb; exact ⟨_,.add k⟩
    · exact a _ lt

def visible (p : List (Tok V)) := p.filter (fun e => e.1 < 3)
@[simp] theorem visible_nil : visible (V:=V) [] = [] := rfl
theorem visible_cons : visible (e::p) = if e.1 < 3 then e::visible p else visible p := by
  simp [visible,List.filter_cons]
@[simp] theorem visible_append : visible (p++q) = visible p ++ visible q := List.filter_append _ _

theorem Gated.puff (g : Gated S h b i t p q) : Puff (h+1) p q := by
  induction g with
  | nil => exact Puff.refl _ _
  | pass _ _ ih => exact ih.more (fun _ k => mute_bar k _) (fun T => (mute_local ..).mpr)
  | add _ ih => exact ih.extra (by rw [mark_tag]; omega)

theorem Gated.clean (g : Gated S h b i t p q) : visible q = visible p := by
  induction g with
  | nil => rfl
  | @pass t e p q _ _ ih =>
    rw [visible_cons,visible_cons,ih,mute]
    split
    · next k => simp [show ¬ e.1 < 3 by omega]
    · rfl
  | add _ ih => rw [visible_cons,mark_tag,ite_eq_right (by omega),ih]

theorem Gated.real (g : Gated S h b i t p q) (T : Finset V) : took T q = took T p := by
  induction g with
  | nil => rfl
  | @pass t e p q _ _ ih =>
    rw [took_cons,took_cons,ih,mute]
    split
    · next k => simp [localAt,show ¬ e.1 < 4 by omega]
    · rfl
  | add _ ih => rw [took_cons,ite_eq_right (mark_inactive _ _ _),ih]

theorem Gated.vol (g : Gated S h b i t p q) (T : Finset V) : Flow.vol T q = Flow.vol T p :=
  congrArg List.length (g.real T)

theorem Gated.len (hb : 0 < b) (g : Gated S h b i t p q) :
    q.length ≤ p.length + Flow.vol S p + t := by
  induction g with
  | nil => simp
  | pass _ _ ih =>
    simp only [length_cons,vol_cons,bump] at ih ⊢; omega
  | add _ ih => rw [length_cons]; omega

def Regulated (S : Finset V) (h b t : ℕ) (p : List (Tok V)) :=
  ∀ y, y <+: p → b * bar h y ≤ b * bar (h+1) y + Flow.vol S y + t ∧
    b * bar (h+1) y + Flow.vol S y + t ≤ b * bar h y + b

theorem Gated.reg (g : Gated S h b i t p q) : Regulated S h b t q := by
  induction g with
  | nil =>
    intro y f; obtain rfl := prefix_nil.mp f
    simp; assumption
  | @pass t e p q ht _ ih =>
    intro y f
    cases y with
    | nil => simpa using ht.le
    | cons u w =>
      obtain ⟨hu,hw⟩ := cons_prefix_cons.mp f
      subst u
      have k := ih w hw
      simp only [bar_cons,mute_same,vol_cons,mute_local,bump,Nat.mul_add] at k ⊢
      omega
  | add _ ih =>
    intro y f
    cases y with
    | nil => simp
    | cons u w =>
      obtain ⟨hu,hw⟩ := cons_prefix_cons.mp f
      subst u
      have k := ih w hw
      simp only [bar_cons,mark_tag,vol_cons,mark_inactive,ite_false,zero_add,
        ite_eq_right (show ¬5+(h+1) ≤ 5+h by omega),ite_eq_left (le_refl (5+h)),Nat.mul_add,mul_one]
      omega

theorem Regulated.gap (a : Regulated S h b 0 p)
    (hx : q <+: p) (hy : y <+: p) (hg : prior h q ≤ bar h y)
    (s : A ⊆ S) : vol A q ≤ vol A y + b + 1 := by
  have hq : q.dropLast <+: p := (dropLast_prefix q).trans hx
  have k : vol A q.dropLast ≤ vol A y + b := by
    rcases prefix_or_prefix_of_prefix hq hy with z|z
    · exact (vol_pre A z).trans (Nat.le_add_right ..)
    have e := (a _ hq).2
    have f := (a _ hy).1
    have g := Nat.mul_le_mul_left b (bar_pre (h+1) z)
    have d := Nat.mul_le_mul_left b hg
    have := vol_diff s z
    unfold prior at d
    omega
  exact (vol_drop A q).trans (Nat.add_le_add_right k _)

end WLMI.Flow
end

/-! # The prefix bound for a complete pipeline -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flow
open Function Finset
variable {V : Type} [DecidableEq V]
  {G : V → List V} {S A B C D H L : Finset V}
  {p q u w y z : List (Tok V)}
  {i j k : V}

  {h b d t : ℕ} {e : Tok V}
open List

def HeightOK (h : ℕ) (p : List (Tok V)) : Prop :=
  ∀ e ∈ p, e.1 < 5 ∨ 5+h ≤ e.1

theorem HeightOK.low (f : HeightOK h p) (hd : d ≤ h) : HeightOK d p := by
  intro e he; specialize f e he; omega

theorem HeightOK.pre (f : HeightOK h p) (k : q <+: p) : HeightOK h q :=
  fun _ he => f _ (k.subset he)

theorem HeightOK.eq (f : HeightOK (h+1) p) : bar h p = bar (h+1) p := by
  unfold bar
  congr 1
  apply List.filter_congr
  intro e he
  specialize f e he
  simp only [decide_eq_decide]
  omega

theorem Gated.ready (g : Gated S h b i t p q) : HeightOK h q := by
  induction g with
  | nil => intro e he; contradiction
  | @pass t e p q ht _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|z
    · unfold mute; split <;> omega
    · exact ih _ z
  | add _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|z
    · rw [mark_tag]; omega
    · exact ih _ z

def weight (h b a F : ℕ) :=
  8*(h+1)^2*a + 2*(h+1)*(b*F) + 64*(h+1)^3*b

def stages (h : ℕ) := 4 * 2^h - 3

theorem stages_succ (h : ℕ) : stages (h+1) = stages h + stages h + 3 := by
  have : 0 < 2^h := by positivity
  simp only [stages,pow_succ]; omega

theorem rate {a s c v w F x y z : ℕ}
    (hb : 0 < b)
    (ha : s+c ≤ a+2*(2*b)+3)
    (hx : x ≤ F+1) (hy : (2*b)*y ≤ (2*b)*F+a)
    (hv : v ≤ a+2*b+3) (hz : z ≤ F+1)
    (hw : w ≤ a+2*b+2) :
    weight h b s x + weight h b c y + (v+(2*b)*(z+1)) + w ≤ weight (h+1) (2*b) a F := by
  have f : b*x+b*y ≤ (2*b)*F + a + b := by
    have k := Nat.mul_le_mul_left b hx
    rw [Nat.mul_add,Nat.mul_one] at k
    simp only [Nat.mul_assoc] at hy ⊢
    omega
  have k : (2*b)*(z+1) ≤ (2*b)*(F+1+1) := by gcongr
  calc
    _ = 8*(h+1)^2*(s+c) + 2*(h+1)*(b*x+b*y) + 64*(h+1)^3*(2*b) +
          (v+(2*b)*(z+1)) + w := by unfold weight; ring
    _ ≤ 8*(h+1)^2*(a+7*b) + 2*(h+1)*((2*b)*F+a+b) + 64*(h+1)^3*(2*b) +
          (a+5*b+(2*b)*(F+1+1)) + (a+4*b) := by
        have ss : s+c ≤ a+7*b := by omega
        gcongr ?_ * ?_ + ?_ * ?_ + _ + (?_ + ?_) + ?_ <;> first | assumption | omega
    _ ≤ _ := by unfold weight; ring_nf; omega

def fee (h b R E l a F : ℕ) := R * weight h b a F + E * (l+1) * stages h

theorem fee_join {a s c v w F x y z n m o r R E : ℕ}
    (hb : 0 < b)
    (ha : s+c ≤ a+2*(2*b)+3)
    (hx : x ≤ F+1) (hy : (2*b)*y ≤ (2*b)*F+a)
    (hv : v ≤ a+2*b+3) (hz : z ≤ F+1)
    (hw : w ≤ a+2*b+2)
    (hm : m ≤ n) (ho : o ≤ n) (hr : r ≤ n) :
    fee h b R E m s x + fee h b R E n c y + (R*(v+(2*b)*(z+1))+E*(m+1)) +
      (R*w+E*o) + E*r ≤ fee (h+1) (2*b) R E n a F := by
  have l := Nat.mul_le_mul_left R (rate (h:=h) hb ha hx hy hv hz hw)
  have t : E*(m+1)*stages h ≤ E*(n+1)*stages h := by gcongr
  have k : E*(m+1) ≤ E*(n+1) := by gcongr
  have f := Nat.mul_le_mul_left E ho
  have g := Nat.mul_le_mul_left E hr
  simp only [fee,stages_succ,Nat.mul_add,Nat.mul_one] at k l t ⊢
  omega

def Billed (S : Finset V) (h b R E : ℕ) (p q : List (Tok V)) (f g : ℕ → ℕ) :=
  ∀ y, y <+: q → ∃ x, x <+: p ∧ Ahead h x y ∧
    g y.length ≤ f x.length + fee h b R E q.length (vol S y) (bar h y)

def Charged (S : Finset V) (h b R E : ℕ) (p : List (Tok V)) (f g : ℕ → ℕ) :=
  ∀ y, y <+: p → ∃ x, x <+: p ∧ Ahead h x y ∧
    (vol S x ≤ vol S y + b) ∧
    g y.length ≤ f x.length + (R*(vol S y+b*(bar h y+1))+E*(p.length+1))

theorem bill_leaf {R E : ℕ} {f g : ℕ → ℕ} (a : Pays 0 p q f g (localBill S R E)) :
    Billed S 0 b R E p q f g := by
  intro v hv
  obtain ⟨x,hx,_,k,_,l⟩ := a v hv
  refine ⟨x,hx,k,l.trans (Nat.add_le_add_left ?_ _)⟩
  have s : stages 0 = 1 := rfl
  rw [localBill,fee,s,Nat.mul_one]
  have := hv.length_le
  gcongr
  · unfold weight; norm_num; omega
  · omega

theorem bill_branch {R E : ℕ} {a c f g j k : ℕ → ℕ}
    (hb : 0 < b) (sep : Disjoint H L) (start : HeightOK (h+1) p)
    (hi : Puff h p q) (cross : Puff (h+1) q u)
    (gate : Gated (H∪L) h (2*b) i 0 u w)
    (lo : Puff h w z)
    (up : Billed H h b R E p q a c)
    (pack : Charged H (h+1) (2*b) R E q c f)
    (issue : Pays (h+1) q u f g (localBill (H∪L) R E))
    (delay : Pays (h+1) u w g j (localBill (H∪L) 0 E))
    (down : Billed L h b R E w z j k) :
    Billed (H∪L) (h+1) (2*b) R E p z a k := by
  intro v hv
  obtain ⟨w₁,hw₁,bw₁,tw₁⟩ := down v hv
  obtain ⟨u₁,hu₁,_,bu₁,du₁,tu₁⟩ := delay w₁ hw₁
  obtain ⟨q₀,hq₀,_,bq₀,dq₀,tq₀⟩ := issue u₁ hu₁
  obtain ⟨q₁,hq₁,bq₁,dq₁,tq₁⟩ := pack q₀ hq₀
  obtain ⟨p₁,hp₁,bp₁,tp₁⟩ := up q₁ hq₁
  have r := bu₁.trans (bw₁.weaken (Nat.le_succ h))
  have s := bq₀.trans r
  have t := bq₁.trans s
  refine ⟨p₁,hp₁,(bp₁.weaken (Nat.le_succ h)).trans t,?_⟩
  obtain ⟨w₂,hw₂,bw₂,dw₂⟩ := lo.cut v hv
  have hg := gate.reg
  have gap : ∀ T ⊆ H∪L, vol T w₁ ≤ vol T v + 2*b + 1 := by
    intro T hT
    have hp : prior h w₁ ≤ bar h w₂ := by rw [bw₂ _ le_rfl]; exact (bw₁ _ le_rfl).trans (prior_le _ _)
    exact (hg.gap hw₁ hw₂ hp hT).trans (by have := dw₂ T; omega)
  have amount : vol H q₁ + vol L v ≤ vol (H∪L) v + 2*(2*b)+3 := by
    rw [vol_add sep]
    have := gap H subset_union_left
    specialize du₁ H; specialize dq₀ H
    omega
  have marks : bar h q₁ ≤ bar (h+1) v + 1 := by
    obtain ⟨x,hx,bx,_⟩ := hi.cut q₁ hq₁
    rw [← bx h le_rfl,(start.pre hx).eq,bx _ (Nat.le_succ h)]
    exact t.bound le_rfl
  have extra : (2*b)*bar h v ≤ (2*b)*bar (h+1) v + vol (H∪L) v := by
    have e := (hg _ hw₂).1
    rw [bw₂ h le_rfl,bw₂ (h+1) (Nat.le_succ h)] at e
    have := dw₂ (H∪L)
    omega
  have wgt : vol (H∪L) u₁ ≤ vol (H∪L) v + 2*b + 2 := by
    have := gap (H∪L) Subset.rfl
    specialize du₁ (H∪L); omega
  have wt : vol H q₀ ≤ vol (H∪L) v + 2*b + 3 := by
    specialize dq₀ (H∪L); have := vol_mono (show H ⊆ H∪L from subset_union_left) q₀; omega
  have len := gate.puff.length.trans lo.length
  have rel := fee_join (h:=h) (R:=R) (E:=E) hb amount marks extra wt (s.bound le_rfl)
    wgt (cross.length.trans len) (hu₁.length_le.trans len) (hw₁.length_le.trans lo.length)
  simp only [localBill,zero_mul,zero_add] at tu₁ tq₀
  omega

end WLMI.Flow
end
