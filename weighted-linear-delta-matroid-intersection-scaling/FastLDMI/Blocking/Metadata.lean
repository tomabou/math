import FastLDMI.Blocking.Dispatch
import FastLDMI.Blocking.Slots

/-! Individual metadata fields. Payload lists are shared by reference.
A label and its private mate have complementary integer prices. -/
namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen Emit Emit.Dir MM
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    {m n d : ℕ} {D h : ℤ} {x : V T I R}

abbrev RackImage (T I R K : Type) (m : ℕ) :=
  Image (V T I R) (Body T I R K) m


namespace Print

def tariff (D h : ℤ) (f : V T I R → ℤ) (p : Card T I R K) : Result ℤ :=
  match p.2 with
  | .source => ⟨h,1+2+1⟩
  | .step k =>
    let b := f p.1
    let j := (k:ℤ)
    ⟨D-b-(j+j),1+2+1+1+1+1+1+1+1⟩
  | .out k _ =>
    let b := f p.1
    let j := (k:ℤ)+1
    ⟨b+(j+j),1+2+1+1+1+1+1+1+1⟩

def grade (D h : ℤ) (f : V T I R → ℤ) (p : Row (V T I R) (Body T I R K)) :
    Result ℤ :=
  match p with
  | none => ⟨0,2+1⟩
  | some (w,b) =>
    let t := tariff D h f w
    if b then ⟨D+1-t.value,2+1+2+4+t.cost+1+1+1⟩
    else ⟨t.value,2+1+2+4+t.cost+1⟩

def key (x : V T I R) (p : Row (V T I R) (Body T I R K)) : Result (V T I R) :=
  match p with
  | none => ⟨x,2+1⟩
  | some ((c,.step _),_) =>
    let w : Result (V T I R) :=
      match c with
      | .inr (.inr z) => ⟨.inr (.inl z),2+1+2+1+2+2⟩
      | _ => ⟨c,2+1+2+1⟩
    ⟨w.value,2+1+1+2+2+w.cost⟩
  | some ((c,_),_) => ⟨c,2+1+1+2+2⟩

def record (p : Row (V T I R) (Body T I R K)) : Result Bool :=
  match p with
  | none => ⟨false,2+1⟩
  | some ((_,.source),_) => ⟨false,2+1+1+1+2+1⟩
  | _ => ⟨true,2+1+1+1+2+1⟩

def origin (p : Row (V T I R) (Body T I R K)) : Result Bool :=
  match p with
  | none => ⟨false,2+1⟩
  | some ((_,.source),b) => ⟨!b,2+1+1+1+2+1+1⟩
  | _ => ⟨false,2+1+1+1+2+1⟩

def items (p : Row (V T I R) (Body T I R K)) : Result (List I) :=
  match p with
  | none => ⟨[],2+1⟩
  | some ((_,.out _ (some z)),false) => ⟨z.2,2+1+2+2+1+2+1+2+1+1⟩
  | _ => ⟨[],2+1+2+2+1+2+1+2+1⟩

variable [Field K]

def unit (x : V T I R) : Result (Word (V T I R) K) :=
  ⟨some ((x,1),x,0),1+1+2+2+2+2⟩

def word (e : V T I R ≃ Fin d) (s : RackImage T I R K m)
    (p : Row (V T I R) (Body T I R K)) : Result (Word (V T I R) K) :=
  match p with
  | none => ⟨none,2+1⟩
  | some ((c,.source),false) =>
    let t := unit c
    ⟨t.value,2+1+2+2+1+2+1+t.cost⟩
  | some ((c,.step k),false) =>
    let r := Dir.get e m s.dir c 0
    if k = 0 ∧ r.value = none then
      let t := key c p
      let u := unit t.value
      ⟨u.value,2+1+2+2+1+2+1+1+5+r.cost+4+2+t.cost+1+u.cost⟩
    else ⟨none,2+1+2+2+1+2+1+1+5+r.cost+4+1⟩
  | some ((_,.out _ (some z)),false) => ⟨z.1,2+1+2+2+1+2+1+2+1+1⟩
  | _ => ⟨none,2+1+2+2+1+2+1+2+1⟩

variable (D h : ℤ) (f : V T I R → ℤ) (s : RackImage T I R K m) (i : Deck.Addr m)

omit [Field K] [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem tariff_spec (p : Card T I R K) :
    (tariff D h f p).value = Layout.value D h f p ∧ (tariff D h f p).cost ≤ 10 := by
  rcases p with ⟨c,w⟩
  cases w <;> simp [tariff,Layout.value,two_mul]

omit [Field K] [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem grade_spec :
    let r := grade D h f (s.read i)
    r.value = Layout.grade s.model D h f i ∧ r.cost ≤ 22 := by
  unfold grade Layout.grade
  rw [show s.model.read = s.read from rfl]
  cases t : s.read i with
  | none => exact ⟨rfl,of_decide_eq_true rfl⟩
  | some p =>
    obtain ⟨w,b⟩ := p
    obtain ⟨a,g⟩ := tariff_spec D h f w
    cases b <;> simp [a] <;> omega

omit [Field K] [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem key_spec (x : V T I R) :
    let r := key x (s.read i)
    r.value = Layout.key s.model x i ∧ r.cost ≤ 18 := by
  unfold key Layout.key
  rw [show s.model.read = s.read from rfl]
  rcases s.read i with _|⟨⟨c,_|k|⟨k,u⟩⟩,b⟩
  · exact ⟨rfl,of_decide_eq_true rfl⟩
  · exact ⟨rfl,of_decide_eq_true rfl⟩
  · rcases c with _|(_|_) <;> exact ⟨rfl,of_decide_eq_true rfl⟩
  exact ⟨rfl,of_decide_eq_true rfl⟩

omit [Field K] [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem bools :
    (origin (s.read i)).value = Layout.terminal s.model i ∧
    (record (s.read i)).value = Layout.member s.model i ∧
    (origin (s.read i)).cost ≤ 9 ∧ (record (s.read i)).cost ≤ 8 := by
  unfold origin record Layout.terminal Layout.member
  rw [show s.model.read = s.read from rfl]
  rcases s.read i with _|⟨⟨c,_|k|⟨k,u⟩⟩,b⟩
  · simp
  all_goals cases b <;> simp

omit [Field K] [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem items_spec : (items (s.read i)).value = Layout.items s.model i ∧
    (items (s.read i)).cost ≤ 15 := by
  unfold items Layout.items
  rw [show s.model.read = s.read from rfl]
  rcases s.read i with _|⟨⟨c,_|k|⟨k,_|u⟩⟩,b⟩
  · simp
  all_goals cases b <;> simp

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem word_spec (e : V T I R ≃ Fin d) (f : Fits m s.dir) :
    let r := word e s (s.read i)
    r.value = Layout.copy s.model i ∧ r.cost ≤ priceAt m d + 60 := by
  simp only [word,Layout.copy,show s.model.read = s.read from rfl,Dir.get_value e f]
  rcases s.read i with _|⟨⟨c,_|k|⟨k,_|u⟩⟩,b⟩
  · simp
  · cases b <;> simp [unit,Word.single]
  · cases b with
    | true => simp
    | false =>
      have := Dir.get_le e m s.dir c 0
      rcases c with _|(_|_) <;> simp [key,Image.model,leftOf,unit,Word.single] <;>
        split <;> simp <;> omega
  all_goals cases b <;> simp

end Print
end
end FastLDMI.Blocking.Regions
