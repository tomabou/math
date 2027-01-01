import WLMI.FieldHeight.Retained
import WLMI.Height.Solver
import WLMI.Generator.StageEntry
import WLMI.Extension.Rational

/-!
# Heights at the two top-level solver calls of all three methods

The input includes the actual padding masks, either objective and arbitrary
coins. The three invocation theorems instantiate the sixth-degree bound
for the pre-screen routines of the generated book. `Invoked.both` gives
it at all outer loop states and saved frames. The translated third method
uses the semantic tape equivalence, the execution of the companion-matrix
simulation and the Eisenstein field attached to the particular ticket.

These statements concern retained dictionaries and values of the candidate
routines, before the outer alarm. They do not identify all primitive operands
in an interrupted instruction trace.
-/

noncomputable section
namespace WLMI.FieldHeight
open Height Epilogue Skin.Final History WLMI.Uniform WLMI.Flag Scalar Gauss WLMI.LV
open WLMI.Height.Flow
variable {K : Type} [Field K] [DecidableEq K] {r n l m : ℕ}

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open WLMI.Skin

/-- One untruncated top-level solver invocation. The alphabet, weights and
initialization come from the argument. The second call receives the actual
output of the first. The predicate on dictionaries also applies to every
interior round and frame covered by the loop contract. -/
def Invoked (s : Alphabet K l) (x : Input K r n) (p : Skin.Call K n m l)
    (P : K → Prop) (a : SignedPrice n) (v : Vec (Word l) n × p.Space × p.Space) : Prop :=
  let O : Origin K l m := ⟨n,r,Matrix.of x.1,Matrix.of x.2.1,s⟩
  let init := Skin.Final.start m (s,x) v.1
  let y := Split.beginMsg init
  let z := Split.againMsg (y,out p y v.2.1)
  O.WideLoop p ∧ O.wIn y ∧ O.wIn z ∧
    (Dictionary.pack y.2.1).each P ∧ (Dictionary.pack z.2.1).each P ∧
    (∀ {s' : Alphabet K l} {D : Dictionary K m},
      ProgramPath O.U O.V m s s' D → D.each P) ∧
    a = Split.save (z,out p z v.2.2)

variable {a b t : ℕ}

theorem invoke_core (s : Alphabet K l) (x : Input K r n) (p : Skin.Call K n m l)
    (P : K → Prop) {π : Flag.Policy} (T : Kit K n r a) (hr : r ≤ m)
    (hp : Split.Computes p π none t b) (hc : p.cost ≤ t)
    (v : (submitOne T hr p hp hc).jet.Space)
    (h : (⟨n,r,Matrix.of x.1,Matrix.of x.2.1,s⟩ : Origin K l m).WideLoop p)
    (height : ∀ {s' : Alphabet K l} {D : Dictionary K m},
      ProgramPath (Matrix.of x.1) (Matrix.of x.2.1) m s s' D → D.each P) :
    Invoked s x p P (out (submitOne T hr p hp hc).jet (s,x) v) v := by
  let O : Origin K l m := ⟨n,r,Matrix.of x.1,Matrix.of x.2.1,s⟩
  have hi := O.submitted T hr p hp hc x.2.2 v
  have he : out (randomize (Skin.Final.startCode T m)) (s,x) v.1 =
      Skin.Final.start m (s,x) v.1 := ((Skin.Final.startCode T m).spec _).1
  dsimp only [Invoked]
  rw [← he]
  exact ⟨h,hi.1,hi.2.1,height hi.1.2,height hi.2.1.2,height,hi.2.2⟩

variable (R : Resources) (h : Domain r n) (hg : Thick r n)

abbrev solver (K : Type) [Field K] [DecidableEq K] :=
  (R.package h hg).program (Twin.world K)

theorem package_loop (O : Origin K (width R.N n) (rank r)) :
    O.WideLoop (solver R h hg K) := by
  dsimp only [solver,Resources.package,Split.CallBound.weaken]
  exact Origin.solve (o:=Twin.world K) O (R.rates h) (h.region hg R.N)
    (R.thin (scaleLog R.N n) (by unfold scaleLog; omega)
      (by unfold Flag.Tiers.samples; omega)) (by decide : 100 ≤ 100) h.size

theorem invoke_book (s : Alphabet K (width R.N n)) (x : Input K r (Dummy.size r n))
    (P : K → Prop) (v : ((Setup.book R h hg).call (K:=K)).Space)
    (height : ∀ {s' : Alphabet K (width R.N n)} {D : Dictionary K (rank r)},
      ProgramPath (Matrix.of x.1) (Matrix.of x.2.1) (rank r) s s' D → D.each P) :
    Invoked s x (solver R h hg K) P (out (Setup.book R h hg).call (s,x) v) v := by
  have hp := (R.package h hg).cert (Twin.world K)
  exact invoke_core s x (solver R h hg K) P (startKit R.q h.pos n)
    (by unfold Skin.Final.rank; omega) hp.1 hp.2 v (package_loop R h hg _) height

variable (A B : Tab ℚ r n) (w : Fin n → ℚ) (x : Dummy.Points r) (i : Bool)

/-- The actual preprocessor for either objective, with arbitrary shared mask. -/
def prepared : Input ℚ r (Dummy.size r n) :=
  ((Border.init i).program.run (WeightBits.input A B w,x)).1

theorem prepared_eq : prepared A B w x i =
    padded A B x (Dummy.weight r (Dummy.objective r i (WeightBits.input A B w).2.2)) :=
  ((Border.init i).spec (WeightBits.input A B w,x)).1

def short (N : ℕ) (y : ℚ) := WeightBits.Height y (chartBound N (inputBits A B w))

/-- First method on either actual padded objective. -/
theorem invoke_radix (v : (byRadix (K:=ℚ) (Setup.book R h hg)).Space) :
    let u := prepared A B w x i
    Invoked (radix ℚ (width R.N n)) u (solver R h hg ℚ) (short A B w R.N)
      (out (byRadix (Setup.book R h hg)) (u,()) v) v := by
  dsimp only
  unfold byRadix at v ⊢
  rw [Flow.input]
  apply invoke_book
  rw [prepared_eq]
  intro s' D hp
  exact retained_first (x:=x) h w hp

/-- Second method on any subset mask, including the zero mask. -/
theorem invoke_mix (c : Coins r (Dummy.size r n))
    (v : (byMix (K:=ℚ) (Setup.book R h hg)).Space) :
    let u := prepared A B w x i
    Invoked (randomWord (width R.N n) u c) u (solver R h hg ℚ) (short A B w R.N)
      (out (byMix (Setup.book R h hg)) (u,c) v) v := by
  dsimp only
  unfold byMix at v ⊢
  rw [Flow.input]
  apply invoke_book
  rw [prepared_eq]
  intro s' D hp
  exact retained_second (x:=x) (v:=c) h w hp

end WLMI.FieldHeight
end

noncomputable section
namespace WLMI.FieldHeight
open Height WLMI.Flag WLMI.Skin WLMI.LV
open WLMI.Height.Flow
variable {K : Type} [Field K] [DecidableEq K] {r n l m : ℕ}

def boundedRound (O : Origin K l m) (P : K → Prop) (z : Split.Round K n m l) :=
  O.wRound z ∧ (Dictionary.pack z.1.2.1).each P

def boundedFrames (O : Origin K l m) (P : K → Prop) (z : Split.Both K n m l) :=
  O.wFrames z ∧ (Dictionary.pack z.1.2.1.1).each P ∧ (Dictionary.pack z.2.2.1.1).each P

/-- Every top-level round and each of its saved dictionaries admits the bound.
The cast identifies the sub-tape of the solver with that of the loop. -/
def BoundedRun (O : Origin K l m) (P : K → Prop) (p : Skin.Call K n m l)
    (x : Skin.Message K n m l) (v : p.Space) : Prop :=
  ∃ (step : Jet K (Split.Round K n m l) (Split.Ending K n m l))
    (restore : Jet K (Split.Both K n m l × Memo n) (Memo n)) (k : ℕ)
    (e : p = (Jet.nest step restore Split.backupD k).input Split.fromZero),
    Nest (boundedRound O P) (boundedFrames O P) step Split.backupD restore k
      (x,0) (cast (congrArg (fun q : Skin.Call K n m l => q.Space) e) v)

theorem bounded_run {O : Origin K l m} {P : K → Prop} {p : Skin.Call K n m l}
    (loop : O.WideLoop p)
    (bound : ∀ {s' : Alphabet K l} {D : Dictionary K m},
      ProgramPath O.U O.V m O.s s' D → D.each P)
    {x : Skin.Message K n m l} (hx : O.wIn x) (v : p.Space) : BoundedRun O P p x v := by
  obtain ⟨step,restore,k,rfl,h,_⟩ := loop
  refine ⟨step,restore,k,rfl,nest _ _ _ _ _ ?_ _ _ ⟨hx,bound hx.2⟩ _⟩
  intro y hy w
  have hz := h y hy.1 w
  cases he : out step y w with
  | inr _ => trivial
  | inl z =>
    rw [he] at hz
    exact ⟨⟨hz.1,bound hz.1.2⟩,hz.2,bound hz.2.1.2,bound hz.2.2.2⟩

theorem Invoked.both {s : Alphabet K l} {x : Input K r n} {p : Skin.Call K n m l}
    {P : K → Prop} {a : SignedPrice n} {v : Vec (Word l) n × p.Space × p.Space}
    (h : Invoked s x p P a v) :
    let O : Origin K l m := ⟨n,r,Matrix.of x.1,Matrix.of x.2.1,s⟩
    let y := Split.beginMsg (Skin.Final.start m (s,x) v.1)
    let z := Split.againMsg (y,out p y v.2.1)
    BoundedRun O P p y v.2.1 ∧ BoundedRun O P p z v.2.2 ∧
      a = Split.save (z,out p z v.2.2) := by
  obtain ⟨hl,hy,hz,_,_,hb,ha⟩ := h
  exact ⟨bounded_run hl hb hy _,bounded_run hl hb hz _,ha⟩

end WLMI.FieldHeight
end

noncomputable section
namespace WLMI.FieldHeight
open Height Epilogue Skin.Final History WLMI.Uniform WLMI.Flag Scalar Gauss WLMI.LV
open WLMI.Height.Flow
variable {K A X Y D : Type} [Field K] [DecidableEq K] [Field A] [DecidableEq A]
    {r n l m d a b t u : ℕ}

set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

theorem pass_value {s : Model.Param K A D} {z : D} (hs : s.Spec u z)
    (p : Jet A X Y) (x : X) (w : p.Space) :
    out (Twin.pass s u p) (x,z) w = out p x w := by
  change (Model.addCost 7 ((p.body.thread s u).wrap.run (z,x,w))).1 = _
  rw [Model.Cmd.thread_run hs]
  rfl

/-- Align the actual translated routine, which uses an arbitrary carrier
field, with the genuine extension candidate, for each tape individually. -/
theorem transport {E : Type} [Field E] [Algebra ℚ E] [NeZero d]
    {z : Roll d} (g : Generator ℚ E (ticket d z)) (B : Book r n l b t)
    (Q : MM.Square) (hd : 0 < d) (hl : l ≤ d) (hh : d ≤ 2*l) (hl' : 0 < l) :
    ∃ e : (rollTrial B Q hd (K:=ℚ)).Space ≃ (B.call (K:=FieldVec g.b)).Space,
      ∀ (x : Input ℚ r n) (v : (rollTrial B Q hd (K:=ℚ)).Space),
      out (rollTrial B Q hd) (x,z) v =
        out B.call (letters g.b hl,convertInput (inclusion g.b) x) (e v) := by
  let p := rollTrial B Q hd (K:=ℚ)
  let q := rollBody B Q hd (K:=ℚ) (fieldVecField g.b) (fieldVecDec g.b)
  let ι := RingHom.id ℚ
  have h : Twin.Joint (Twin.graph ι)
      (Twin.pair (inRel r n (Twin.graph ι)) (rollRel d)) (signRel n) p q :=
    roll_paired B Q hd (Twin.graph ι) _ _ _ _
  obtain ⟨e,he⟩ := h.tape.matching
  refine ⟨e,fun x v => ?_⟩
  have h₀ : Twin.Result (signRel n) (p.run (x,z) v) (q.run (x,z) (e v)) :=
    h.body.eval ι ⟨⟨⟨fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩,fun _ _ => rfl⟩,he v⟩
  apply (sign_eq h₀.1).trans
  let R := Gauss.fast (a:=2) (d:=1) (K:=ℚ) Q (by decide) hd le_rfl le_rfl
  have hu : 2000*(d+1)^6+Rapid.reduction Q d < rate Q l := by
    have ht := allowance Q hd hh
    ring_nf at ht ⊢; omega
  change out q (x,z) (e v) = _
  unfold q rollBody
  erw [Flow.input]
  dsimp only
  rw [g.record_eq hl x]
  exact pass_value (g.dynamic_spec R hu) (B.call (K:=FieldVec g.b)) _ (e v)

/-- A number-field witness exists for every positive degree and every ticket. -/
theorem ticket_field (c : Uniform.Ticket d) (hd : 0 < d) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E), Nonempty (Generator ℚ E c) := by
  cases d with
  | zero => omega
  | succ k =>
    let _ := Rational.irreducible c
    exact ⟨Rational.NumberField c,inferInstance,inferInstance,⟨Rational.generator c⟩⟩

section
variable (R : Resources) (h : Domain r n) (hg : Thick r n)
    (U V : Tab ℚ r n) (w : Fin n → ℚ) (x : Dummy.Points r) (i : Bool)

abbrev rollDegree (R : Resources) (n : ℕ) := Setup.degree (width R.N n)

theorem roll_prime (R : Resources) (n : ℕ) :
    (rollDegree R n).Prime := (Setup.prime_degree _).1

theorem roll_long (R : Resources) (n : ℕ) :
    width R.N n ≤ rollDegree R n := (Setup.prime_degree _).2.le

/-- Every shell tape can be read as a tape of the actual solver over
the ticket's number field. No good-ticket hypothesis is necessary. -/
theorem invoke_roll (z : Roll (rollDegree R n)) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E)
      (g : Generator ℚ E (ticket (rollDegree R n) z))
      (e : (rollTrial (Setup.book R h hg) R.q (roll_prime R n).pos (K:=ℚ)).Space ≃
        ((Setup.book R h hg).call (K:=FieldVec g.b)).Space),
      ∀ v,
        let a := out (rollTrial (Setup.book R h hg) R.q (roll_prime R n).pos)
          (prepared U V w x i,z) v
        Invoked (letters g.b (roll_long R n)) (convertInput (inclusion g.b) (prepared U V w x i))
          (solver R h hg (FieldVec g.b)) (fun y => ∀ j, short U V w R.N (load y j)) a (e v) := by
  obtain ⟨E,f,alg,⟨g⟩⟩ := ticket_field (ticket (rollDegree R n) z) (roll_prime R n).pos
  let _ : NeZero (rollDegree R n) := ⟨(roll_prime R n).ne_zero⟩
  have hl : 0 < width R.N n := by unfold width Flag.Tiers.samples; omega
  obtain ⟨e,he⟩ := transport g (Setup.book R h hg) R.q (roll_prime R n).pos (roll_long R n)
    (Setup.degree_le hl) hl
  refine ⟨E,f,alg,g,e,fun v => ?_⟩
  dsimp only
  rw [he]
  apply invoke_book
  rw [prepared_eq]
  intro s' D hp
  exact retained_third (x:=x) h w g (roll_long R n) hp

end
end WLMI.FieldHeight
end
