import Rank2.Large.Order
import Rank2.Large.PutMask
import Rank2.Large.Ordinal
import Rank2.Large.Look
import Rank2.Large.KeyRead
import Rank2.Large.Side

/-! Same-colour decoding and verification. All keys of the proposal
table are fixed independently of the input field and values. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Look
open Matrix Code Run Finset Rank2.Large.Dense Flow

variable {X T C U K : Type} [Field K] [DecidableEq K]
  [Fintype X] [Online.Address X] [Online.Numbered X] [Fintype T] [Online.Address T] [Fintype U] [Online.Address U] [Fintype C] [Online.Address C] [DecidableEq X] [DecidableEq U] [DecidableEq C]
  {l b : ℕ} {k : Keys X U l} {M : Marking X T C} {S : Finset X}
  {Y : C × Bool → Matrix U T K} {g : Gauge K} {x y : X} {c : C}

abbrev Base (C U T : Type) := Both (Screen C U T) (Keys.Directory U)
abbrev Board (C U T X : Type) := Both (Base C U T) (PutMask.Map X)
abbrev Task (C U T X : Type) := Flow (Board C U T X) (Board C U T X) (Option X)

def inspect (M : Marking X T C) (y : X) (c : C) : Code (Board C U T X) Flag :=
  Tests.both (.atIdx .snd y) (matchKey (M.colour y) c)

def verify (k : Keys X U l) (M : Marking X T C)
    (x : X) (c : C) : Option X → Task C U T X
  | none => .ret none
  | some y => Flow.test (inspect M y c)
    (Flow.test (.seq .fst (.seq .fst (aligned k M x y))) (.ret (some y)) (.ret none)) (.ret none)

def probe (M : Marking X T C) (x : X) (c : C) :
    Flow (Base C U T) (Base C U T) (Option X) :=
  ((scanAll (locate M x c false)).left _).bind fun u =>
    ((scanAll (locate M x c true)).left _).bind fun v => (Keys.lookup X U u v).right _

def ask (k : Keys X U l) (M : Marking X T C) (x : X) (c : C) : Task C U T X :=
  ((probe M x c).left _).bind (verify k M x c)

omit [Fintype T] [Fintype U] [Fintype C] [DecidableEq U] [DecidableEq C] [Online.Address X] [Online.Numbered X] [Online.Address T] [Online.Address U] [Online.Address C] in
theorem membership (Y : C × Bool → Matrix U T K) (t : U × U → ℕ) (S : Finset X)
    (y : X) (h : K → ℕ) :
    Tests (.atIdx .snd y : Code (Board C U T X) Flag) h ((lift Y,t),PutMask.bits S)
      (y ∈ S) 2 0 :=
  PutMask.read_ok ⟨rfl,le_rfl,le_rfl⟩ y

def Found (M : Marking X T C) (S : Finset X) (Y : C × Bool → Matrix U T K)
    (x : X) (c : C) (y : X) :=
  (y ∈ S ∧ M.colour y = c) ∧ Collinear M Y x y

def charge (C U : Type) [Fintype C] [Fintype U] :=
  Fintype.card U*26 + chunk C U + 17

omit [Fintype X] [Fintype T] [Fintype C] [Fintype U] [DecidableEq C] [DecidableEq X]
  [DecidableEq K] in
omit [Online.Address X] [Online.Numbered X] [Online.Address T] [Online.Address U] [Online.Address C] in
theorem hit_key (h : Identifies k M S Y) (hf : Found M S Y x c y) (s : Bool)
    {u : Option U} (hu : Hit (fun i => Y (c,s) i (M.tag x) ≠ 0) u) :
    u = some (k.key s y) := by
  obtain ⟨⟨hy,rfl⟩,he⟩ := hf
  cases u with
  | none => exact False.elim (hu _ ((h.at_key hy he s _).mpr rfl))
  | some j => exact congrArg some ((h.at_key hy he s j).mp hu)

omit [Online.Address X] [Online.Numbered X] [Online.Address T] in
theorem verify_ok (t : U × U → ℕ) (hy : ∀ i, Small g b (Y i)) (h : Identifies k M S Y)
    (hx : x ∈ S) {r : Option X} (hd : ∀ y, Found M S Y x c y → r = some y) :
    ∃ z, Hit (Found M S Y x c) z ∧
      Holds (verify k M x c r) (height g)
        ((lift Y,t),PutMask.bits S) ((lift Y,t),PutMask.bits S) z (chunk C U + 14) (high b) := by
  cases r with
  | none =>
    exact ⟨none,(fun y he => by cases hd y he),
      Holds.weaken (ret_spec _ _ _) (Nat.zero_le _) (Nat.zero_le _)⟩
  | some y =>
    have hi := (membership Y t S y (height g)).and (matchKey_ok (M.colour y) c _ _)
    have no (hn : ¬ Found M S Y x c y) : Hit (Found M S Y x c) none := by
      intro z hz
      have he := Option.some.inj (hd z hz)
      exact hn (he.symm ▸ hz)
    rw [verify]
    by_cases hc : y ∈ S ∧ M.colour y = c
    · have hh : Tests (.seq .fst (.seq .fst (aligned k M x y)) : Code (Board C U T X) Flag)
          (height g) ((lift Y,t),PutMask.bits S) (Collinear M Y x y) (chunk C U) (high b) := by
        simpa only [Tests,Code.run,Run.bind,Run.pure,Meets,zero_add,zero_max] using
          aligned_ok hy h hx hc.1
      by_cases he : Collinear M Y x y
      · exact ⟨some y,⟨hc,he⟩,Holds.weaken (test_yes (hi.yes hc)
          (test_yes (hh.yes he) (ret_spec _ _ _))) (by omega) (by omega)⟩
      · exact ⟨none,no (fun hv => he hv.2),Holds.weaken (test_yes (hi.yes hc)
          (test_no (hh.no he) (ret_spec _ _ _))) (by omega) (by omega)⟩
    · exact ⟨none,no (fun hv => hc hv.1),Holds.weaken
        (test_no (hi.no hc) (ret_spec _ _ _)) (by omega) (Nat.zero_le _)⟩

omit [Online.Address T] in
theorem ask_ok (hy : ∀ i, Small g b (Y i)) (h : Identifies k M S Y)
    {t : U × U → ℕ} (ht : k.Ready t) (hx : x ∈ S) (c : C) :
    ∃ z, Hit (Found M S Y x c) z ∧
      Holds (ask k M x c) (height g) ((lift Y,t),PutMask.bits S) ((lift Y,t),PutMask.bits S) z
        (charge C U) (high b) := by
  obtain ⟨u,hu,hw⟩ := scanAll_spec (locate_ok hy M x c false)
  obtain ⟨v,hv,hw'⟩ := scanAll_spec (locate_ok hy M x c true)
  obtain ⟨r,hr,he⟩ := Keys.lookup_ok ht u v (height g)
  have hd (y : X) (hf : Found M S Y x c y) : r = some y :=
    hr y (hit_key h hf false hu) (hit_key h hf true hv)
  obtain ⟨z,hz,hq⟩ := verify_ok t hy h hx hd
  have h₁ := he.right (C := Screen C U T) (lift Y)
  have h₂ := (hw'.left (C := Keys.Directory U) t).bind
    (f := fun v => (Keys.lookup X U u v).right (Screen C U T)) h₁
  have h₃ := (hw.left (C := Keys.Directory U) t).bind
    (f := fun u => ((scanAll (locate M x c true)).left (Keys.Directory U)).bind fun v =>
      (Keys.lookup X U u v).right _) h₂
  have h₄ := (h₃.left (C := PutMask.Map X) (PutMask.bits S)).bind (f := verify k M x c) hq
  exact ⟨z,hz,h₄.weaken (by unfold charge; omega) (by unfold high; omega)⟩

end Rank2.Large.Look
