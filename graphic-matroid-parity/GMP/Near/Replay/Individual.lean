import GMP.Near.Replay.Read
import GMP.Near.Fixed.Pipeline
import GMP.Outer.Powers
import GMP.Time.Bands

/-!
# Loading the ordered dictionary and correction table together

The logarithmic search depth is calculated by scalar doubling.
In particular an empty pivot history is a valid input.
-/

namespace GMP.Near.Replay

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

abbrev Deck := Sheet × ℕ × Index × Array Bit

def height (d : Sheet) := Time.width (width d)
def volume (d : Sheet) := (d.1+1)^3
def access (d : Sheet) := height d+1

structure Ready (z : Deck) : Prop where
  depth : z.2.1 = height z.1
  sorted : Sorted z.1 z.2.2.1
  stored : Stores (span z.1.1) (replay (matrix z.1 z.2.2.1) z.1.1) z.2.2.2

def depth (d : Sheet) := Cost.bind (widthCode.run d) Outer.bits
def setup := Fixed.stage depth (fun z : Sheet × ℕ => Fixed.stage order update z.1)
def prepare (d : Sheet) : Run Deck := keep d (setup d)

theorem checkedDepth : Checked Bit (fun d => keep d (depth d)) :=
  letKeep widthCode.check (.output (Outer.checkedBits (.snd .arg)) (.split .fst .arg))

theorem checkedPrepare : Checked Bit prepare :=
  checkedStage checkedDepth (checkedLeft (checkedStage checkedOrder checkedUpdate))

theorem height_lt (d : Sheet) : width d < 2^height d := by
  have h : 2*width d ≤ 2^height d := Nat.le_pow_clog (by decide) _
  have : 0 < 2^height d := by positivity
  omega

theorem depth_spec : ∃ C : ℕ, ∀ d, (depth d).1 = height d ∧ (depth d).2 ≤ C*(d.1+1) := by
  obtain ⟨A,h⟩ := widthCode.bounded
  refine ⟨A+216,?_⟩
  intro d
  obtain ⟨e,b⟩ := Outer.bits_spec (width d)
  have a := Outer.width_le (width d)
  have q := h d
  simp only [depth,Cost.bind,widthCode.value,e]
  refine ⟨rfl,?_⟩
  rw [Nat.mul_succ,Nat.add_mul]
  unfold width at *
  omega

theorem prepare_spec : ∃ C : ℕ, ∀ d, let z := prepare d
    z.1.1 = d ∧ Ready z.1 ∧ z.2 ≤ C*volume d := by
  obtain ⟨A,h⟩ := depth_spec
  obtain ⟨B,o⟩ := order_spec
  obtain ⟨C,t⟩ := update_spec
  refine ⟨A+B*576+C+2,?_⟩
  intro d
  obtain ⟨eq,a⟩ := h d
  obtain ⟨s,b⟩ := o d
  obtain ⟨v,c⟩ := t d (order d).1
  simp only [prepare,Reduction.ArrayCode.keep,setup,Fixed.stage,Cost.bind]
  refine ⟨trivial,⟨eq,s,v⟩,?_⟩
  have u : d.1+1 ≤ volume d := by unfold volume; nlinarith [Nat.zero_le (d.1^3)]
  have w : (width d+1)^2 ≤ 576*volume d := by
    unfold width volume
    nlinarith [Nat.zero_le (d.1^3)]
  have := a.trans (Nat.mul_le_mul_left A u)
  have := b.trans (Nat.mul_le_mul_left B w)
  change _ ≤ C*volume d at c
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc B]
  omega

theorem access_le (d : Sheet) : access d ≤ 24*d.1+1 :=
  Nat.add_le_add_right (Outer.width_le (width d)) 1

theorem level_le {n ℓ c : ℕ} {d : Sheet} (h : d.1 ≤ c*Time.size n ℓ) :
    access d ≤ (48*c+2)*Time.levels n ℓ := by
  have cap : height d ≤ 48*c + Nat.clog 2 (Time.size n ℓ) := by
    rw [height,Time.width,Nat.clog_le_iff_le_pow (by decide : 1 < 2),pow_add]
    have u := Nat.lt_pow_self (a := 2) (n := 48*c) (by decide)
    have v := Nat.le_pow_clog (by decide : 1 < 2) (Time.size n ℓ)
    exact le_trans (show 2*width d ≤ 48*c*Time.size n ℓ by
      rw [Nat.mul_assoc]
      unfold width
      omega) (Nat.mul_le_mul u.le v)
  unfold access Time.levels
  simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul]
  omega

end GMP.Near.Replay

/-! # Obtaining the six addresses of either side -/

namespace GMP.Near.Replay

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

abbrev Lookup := Deck × Letters
abbrev Scratch := Sheet × ℕ × Array Bit × Letters

def loan (v : Lookup × ℕ) : Scratch × Order.Call :=
  ((v.1.1.1,v.1.1.2.1,v.1.1.2.2.2,v.1.2),
    (v.1.1.2.2.1,v.2,v.1.1.2.1),v.1.2.1)

def restore (v : Scratch × Order.Call) : Lookup × ℕ :=
  (((v.1.1,v.1.2.1,v.2.1.1,v.1.2.2.1),v.1.2.2.2),v.2.1.2.1)

def keys (v : Lookup) :=
  Cost.bind (widthCode.run v.1.1) fun n => Order.locate (loan (v,n)).2

def encode (v : Lookup) :=
  Cost.bind (keys v) fun k => Cost.bind (lettersCode.run (v.1.1.1,k,v.2.2)) ret

theorem checkedKeys : Checked Bit (fun v => keep v (keys v)) := by
  have pre : Move Bit loan := by unfold loan; certify_cost
  have post : Move Bit restore := by unfold restore; certify_cost
  exact letKeep (.input (.fst (.fst .arg)) widthCode.check)
    (.output (checkedFocus pre post (fun _ => rfl) Order.checkedLocate) (.split .fst .arg))

theorem checkedEncode : Checked Bit (fun v => keep v (encode v)) := by
  have q : View Bit (fun v : Lookup × Radix.Key => (v.1.1.1.1,v.2,v.1.2.2)) :=
    by certify_cost
  exact joinKeep checkedKeys (.bind (.input q lettersCode.check)
    (.value (.split .fst .arg)))

theorem encode_spec : ∃ C : ℕ, ∀ {z : Deck}, Ready z → ∀ r e,
    let q := encode (z,r,e)
    Encoded z.1 z.2.2.1 r e q.1 ∧ q.2 ≤ C*access z.1 := by
  obtain ⟨A,s⟩ := Order.locate_spec
  obtain ⟨B,t⟩ := widthCode.bounded
  obtain ⟨D,w⟩ := lettersCode.bounded
  refine ⟨A+B+D+3,?_⟩
  intro z h r e
  have small : width z.1 < 2^z.2.1 := h.depth.symm ▸ height_lt z.1
  obtain ⟨u,v⟩ := s h.sorted small r
  have a := t z.1
  have b := w (z.1.1,(Order.locate ((z.2.2.1,width z.1,z.2.1),r)).1,e)
  simp only [encode,keys,Cost.bind,widthCode.value,loan,lettersCode.value,ret]
  refine ⟨⟨_,u,rfl⟩,?_⟩
  rw [access,← h.depth,Nat.mul_succ,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  rw [Nat.mul_succ] at v
  omega

end GMP.Near.Replay

/-! # Exact individual contacts, including exceptional pairs -/

namespace GMP.Near.Replay

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

abbrev Argument := Letters × Letters × Bit
abbrev Call := Deck × Argument

def codes := Fixed.both (fun z : Call => encode (z.1,z.2.1))
  (fun z => encode (z.1,z.2.2.1))

theorem checkedCodes : Checked Bit (fun z => keep z (codes z)) := by
  have pre₁ : Move Bit (fun z : Call => (z.2,z.1,z.2.1)) := by certify_cost
  have pre₂ : Move Bit (fun z : Call => (z.2,z.1,z.2.2.1)) := by certify_cost
  have post : Move Bit (fun z : Argument × Lookup => (z.2.1,z.1)) := by certify_cost
  exact checkedBoth (checkedFocus pre₁ post (fun _ => rfl) checkedEncode)
    (checkedFocus pre₂ post (fun _ => rfl) checkedEncode)

def corrected (z : Call × Letters × Letters) :=
  let n := span z.1.1.1.1
  let q := total ((n,z.1.1.2.2.2),z.2)
  plus (z.1.2.2.2,q)

def correctedCode : Formula Bit corrected := by fixed_formula [plusCode,totalCode]

def individual (z : Call) :=
  Cost.bind (codes z) fun p => Cost.bind (correctedCode.run (z,p)) ret

theorem checkedIndividual : Checked Bit (fun z => keep z (individual z)) :=
  joinKeep checkedCodes (.bind correctedCode.check (.value (.split .fst .arg)))

variable {J : Type} {h : Path J} {x y : J} {r z : Radix.Key}
  {e g : Pair} {p : Deck}

def Exact (h : Path J) (p : Deck) :=
  Captured h p.1 ∧ Ready p ∧ Walk h p.1.1

theorem individual_spec : ∃ C : ℕ, ∀ {J : Type} {h : Path J} {p : Deck}, Exact h p →
    ∀ {x y : J}, h.upper p.1.1 x → h.lower p.1.1 y →
    ∀ {r e z g}, First h p.1 x r e → Last h p.1 y z g →
    let out := individual (p,(r,e),(z,g),h.value 0 x y)
    out.1 = h.value p.1.1 x y ∧ out.2 ≤ C*access p.1 := by
  obtain ⟨A,run⟩ := encode_spec
  obtain ⟨B,t⟩ := correctedCode.bounded
  refine ⟨2*A+B+4,?_⟩
  intro J h p hp x y on live r e z g f l
  obtain ⟨v,s,w⟩ := hp
  obtain ⟨one,u⟩ := run s r e
  obtain ⟨two,c⟩ := run s z g
  have b := t ((p,(r,e),(z,g),h.value 0 x y),(encode (p,r,e)).1,(encode (p,z,g)).1)
  simp only [individual,codes,Fixed.both,Cost.bind,ret,correctedCode.value]
  refine ⟨v.total s.sorted s.stored w on live f l one two,?_⟩
  have pos : 0 < access p.1 := Nat.succ_pos _
  have := Nat.mul_le_mul_left B pos
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2]
  omega

end GMP.Near.Replay
