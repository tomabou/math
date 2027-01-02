import NR53.SilentFeesSeal
import NR53.SilentEditPull

/-! Both the promotion test and the earliest winning partner are computed by scans of the charged length. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Splice
open Front Panel Scope OrderTree
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j k : ℕ}
variable {x : I → X} {B : I → Data F} {N K J ℓ : I → ℕ}
  {V : I → Plate F} {D : I → Ids} {Q : I → Index} {Y : I → Stick F}
variable {S : I → Strip F}
open NR53.Front.Look
variable {E : I → Keys} {R : I → Reserve.Dir} {A : I → Mem ℕ} {P : I → ℕ}
variable {U : I → Tablet F}
variable {L : I → Union.Links} {A₀ : I → Bool}

theorem paid_winner (e : GroupRate U K D T) (b : Paid F x B T) (u : Paid F x U T)
    (k : Paid F x K T) (d : Paid F x D T) :
    Paid F x (fun i => winner (B i) (Look.exposed (U i).1 (U i).2.1 (U i).2.2.1)
      (K i) (D i)) T :=
  (group_stat e b u k d k Fixed.left.snd.fst).fst.snd.thenFixed
    (Fixed.var.dec (.num 1)) e.2.time

theorem paid_promote (e : GroupRate U K D T) (b : Paid F x B T) (u : Paid F x U T)
    (k : Paid F x K T) (d : Paid F x D T) (y : Paid F x Y T) :
    Paid F x (fun i => promote (B i) (Look.exposed (U i).1 (U i).2.1 (U i).2.2.1)
      (K i) (Y i) (D i)) T := by
  have v : Fixed F (fun w : Header × ℕ => if w.1.1 = w.2 then 0 else 1) :=
    .by_test (Fixed.left.fst.eq Fixed.right) (.num 0) (.num 1)
  have a := (group_stat e b u k d y.snd.fst v).fst.fst.thenFixed (Fixed.var.eq (.num 0)).neg e.2.time
  exact (a.pair y.snd.snd).thenFixed (Fixed.left.either Fixed.right.isZero.neg) e.2.time

/-! The same branch that chooses whether to merge contracts the partners or returns the old physical directory. -/
theorem paid_fuse (e : GroupRate U K D T)
    (b : Paid F x B T) (u : Paid F x U T) (k : Paid F x K T)
    (j : Paid F x J T) (d : Paid F x D T) :
    Paid F x (fun i => fuseDir (B i) (U i).1 (U i).2.1 (U i).2.2.1 (K i) (J i) (D i)) T := by
  have t := e.1.time
  have a := (b.snd.fst.pair j).thenFixed (Fixed.left.get Fixed.right) t
  have r := u.snd.snd.fst
  have w := (r.fst.pair (k.pair (a.pair (paid_tabs b d t e.1.count)))).seq
    (Union.paid_many (fun i => (U i).2.2.1.1) K (fun i => (B i).2.1 (J i))
      (fun i => hubs (B i) (D i)) t e.1.pos e.1.length)
  exact paid_seal (J:=fun i => keyAt (B i) (U i).2.2.1 (K i) (J i))
    u.fst u.snd.fst r w (paid_key b r k j t e.1.height) e.accessed

theorem paid_consolidate (e : GroupRate U K D T)
    (b : Paid F x B T) (u : Paid F x U T) (k : Paid F x K T)
    (y : Paid F x Y T) (d : Paid F x D T) :
    Paid F x (fun i => consolidate (B i) (U i).1 (U i).2.1 (U i).2.2.1
      (K i) (Y i) (D i)) T := by
  have q := paid_promote e b u k d y
  have w := paid_fuse e b u k (paid_winner e b u k d) d
  exact Paid.choose e.2.time q (w.pull Subtype.val) (u.snd.snd.fst.pull Subtype.val)

/-! Charge the explicit release and the actual insertion computed from the frontier. -/
theorem paid_withdraw (u : Paid F x U T) (n : Paid F x N T)
    (e : ∀ i, (access (U i).1.1.1:ℝ) ≤ T i) :
    Paid F x (fun i => withdraw (U i) (N i)) T := by
  have z := (OrderTree.Log.paid_releaseAt F).pull (fun i => ((U i).1.1,N i))
  have g := (u.fst.fst.pair n).seq (z.mono e)
  exact ((u.fst.fst.fst.pair g).pair u.fst.snd).pair u.snd

theorem paid_publish (u : Paid F x U T) (n : Paid F x N T)
    (b : Paid F x A₀ T) (y : Paid F x Y T) (d : Paid F x R T) (j : Paid F x J T) (h : Budget T)
    (e : ∀ i, (OrderTree.Log.placeCost (insertion (U i) (N i) (A₀ i)):ℝ) ≤ T i) :
    Paid F x (fun i => publishAt (U i) (N i) (A₀ i) (Y i) (R i) (J i)) T := by
  have z := (OrderTree.Log.paid_placeAt F).pull (fun i => insertion (U i) (N i) (A₀ i))
  have g := (u.fst.fst.pair (u.fst.snd.fst.pair (n.pair b))).seq (z.mono e)
  have v := u.fst.snd.fst.thenFixed (Fixed.var.inc (.num 1)) h
  have a := (u.fst.snd.snd.pair (n.pair y.snd)).thenFixed
    (Fixed.left.put Fixed.right.fst Fixed.right.snd) h
  have e := (j.pair u.snd.snd.snd).thenFixed (Fixed.left.pushId Fixed.right) h
  exact ((u.fst.fst.fst.pair g).pair (v.pair a)).pair (u.snd.fst.pair (d.pair e))

/-! Full charge on a posting, including physical cell retrieval, direction correction, both list sweeps, contractions, and leaf insertion. -/
theorem paid_postAt (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => dropGrid (B i)) T) (u : Paid F x U T)
    (r : Paid F x V T) (w : Paid F x ℓ T)
    (q : Paid F x Q T) (k : Paid F x K T) (n : Paid F x N T) (a : Paid F x A₀ T)
    (l : ∀ i, 1 ≤ K i)
    (e : ∀ i, (postRate (U i) (Q i) (K i) (N i) (ℓ i):ℝ) ≤ T i)
    (m : ∀ i, (OrderTree.Log.placeCost (insertion (U i) (N i) (A₀ i)):ℝ) ≤ T i) :
    Paid F x (fun i => postAt (B i) (U i) (Q i) (K i) (N i) (A₀ i)) T := by
  have c := post_groups B l e
  have v (i) := post_parts (U i) (Q i) (K i) (N i) (ℓ i)
  have y := paid_corrected (B:=B) h b u r w k n
    (fun i => (Nat.cast_le.mpr (v i).2.1).trans (e i)) c.1.height
  have d := paid_contacts (B:=B) (K:=K) h b u r w q n y c.1.time
    (fun i => (Nat.cast_le.mpr (v i).2.2).trans (e i))
  have f := paid_consolidate c b u k y d
  have v := paid_key b u.snd.snd.fst k (paid_winner c b u k d) c.1.time c.1.height
  exact paid_publish u n a y f v c.1.time m

/-! A cached raw answer, a sparse directory and an agenda suffice to follow the parent chain. All subsequent steps are free of physical matrix reads. -/
section
variable {a : Data F} {p p' : Tablet F} {q : Index} {t : ℕ}
  {d₀ d₁ : Ids} {D' : I → Ids} {U' : I → Tablet F} {L₀ : I → ℕ}

abbrev Carrier (F : Type) := ((Data F × Tablet F) × ℕ × ℕ × Reply) × Ids

def charging (v : Carrier F) : ℝ := Look.toll v.1.2.1 v.1.1.2

def sending (v : Carrier F) :=
  let z := asOffice v.1.1.1 v.1.1.2
  press v.1.2.2.2 (card z v.1.2.1 v.1.2.2.1).2.1

def sendUp (v : Carrier F) : Carrier F :=
  let a := v.1.1.1
  let p := v.1.1.2
  let z := asOffice a p
  let k := v.1.2.1
  let i := v.1.2.2.1
  (((a,raisePart a p k i),v.1.2),jot z k (jot z k v.2 i) (boss z k i-1))

def mobilize (a : Data F) (p : Tablet F) (q : Index) (k i : ℕ) (d : Ids) : Carrier F :=
  (((dropGrid a,p),k,i,raw (history a p.1).1 q i),d)

theorem charging_parts (v : Carrier F) :
    (access v.1.1.2.1.1.1:ℝ) ≤ charging v ∧ (v.1.2.1:ℝ) ≤ charging v :=
  ⟨Nat.cast_le.mpr (Nat.le_add_left ..),Nat.cast_le.mpr (Nat.le_add_right ..)⟩

theorem charging_ok : Budget (charging (F:=F)) := fun v =>
  (access_budget (fun u : Carrier F => u.1.1.2.1.1.1) v).trans (charging_parts v).1

theorem paid_dropGrid (b : Paid F x B T) (l : Budget T) :
    Paid F x (fun i => dropGrid (B i)) T :=
  b.fst.pair (b.snd.fst.pair (((Fixed.lit 0).empty.empty.paid x l).pair b.snd.snd.snd))

end

/-! Both rising and explicit activation avoid all factored-matrix reads after the parent choice. -/
theorem paid_raise (b : Paid F x (fun i => dropGrid (B i)) T) (u : Paid F x U T)
    (k : Paid F x K T) (i : Paid F x N T)
    (e : ∀ i, (access (U i).1.1.1:ℝ) ≤ T i) (l : ∀ i, (K i:ℝ) ≤ T i) :
    Paid F x (fun t => raisePart (B t) (U t) (K t) (N t)) T := by
  have g : Budget T := fun i => (access_budget (fun j => (U j).1.1.1) i).trans (e i)
  have j := (paid_boss (B:=B) b u k i e l).thenFixed (Fixed.var.dec (.num 1)) g
  have v := paid_liftDir b u k i j e l
  have q := paid_key b u.snd.snd.fst k j g l
  have d := (q.pair u.snd.snd.snd).thenFixed (Fixed.left.pushId Fixed.right) g
  exact u.fst.pair (u.snd.fst.pair (v.pair d))

theorem paid_awaken (b : Paid F x (fun i => dropGrid (B i)) T) (u : Paid F x U T)
    (i : Paid F x N T) (j : Paid F x J T) (l : Budget T) :
    Paid F x (fun t => awakenAt (B t) (U t) (N t) (J t)) T := by
  have v := Fixed.var (F:=F) (X:=Data F × Dir × ℕ × ℕ)
  have z := (b.pair (u.snd.snd.fst.pair (i.pair j))).thenFixed
    (fixed_openAt v.fst v.snd.fst v.snd.snd.fst v.snd.snd.snd) l
  have q := (b.snd.fst.pair i).thenFixed (Fixed.left.get Fixed.right) l
  have d := (q.pair u.snd.snd.snd).thenFixed (Fixed.left.pushId Fixed.right) l
  exact u.fst.pair (u.snd.fst.pair (z.pair d))

/-! Account for the parent test, two calls to append identifiers and a directory union in each iteration. -/
section
variable {a : Data F} {p p' : Tablet F} {q : Index} {t : ℕ}
  {d₀ d₁ : Ids} {D' : I → Ids} {U' : I → Tablet F} {L₀ : I → ℕ}

theorem paid_jot (b : Paid F x (fun i => dropGrid (B i)) T) (u : Paid F x U T)
    (k : Paid F x K T) (d : Paid F x D T) (j : Paid F x J T)
    (e : ∀ i, (access (U i).1.1.1:ℝ) ≤ T i) (l : ∀ i, (K i:ℝ) ≤ T i) :
    Paid F x (fun i => jot (asOffice (B i) (U i)) (K i) (D i) (J i)) T := by
  have g : Budget T := fun i => (access_budget (fun j => (U j).1.1.1) i).trans (e i)
  exact ((paid_card (B:=B) b u k j e l).fst.pair (j.pair d)).thenFixed
    (Fixed.left.pushId (Fixed.right.fst.pushId Fixed.right.snd)) g

theorem paid_sending : Paid F id (sending (F:=F)) charging := by
  have x := Paid.input (F:=F) (a:=@id (Carrier F)) (T:=charging)
  have z := paid_dropGrid x.fst.fst.fst charging_ok
  have y := paid_card (B:=fun v : Carrier F => v.1.1.1) z x.fst.fst.snd x.fst.snd.fst
    x.fst.snd.snd.fst (fun i => (charging_parts i).1) (fun i => (charging_parts i).2)
  exact (x.fst.snd.snd.snd.pair y.snd.fst).thenFixed (fixed_press Fixed.left Fixed.right) charging_ok

theorem paid_sendUp : Paid F id (sendUp (F:=F)) charging := by
  have x := Paid.input (F:=F) (a:=@id (Carrier F)) (T:=charging)
  let b := fun v : Carrier F => v.1.1.1
  have z := paid_dropGrid x.fst.fst.fst charging_ok
  have u := x.fst.fst.snd
  have k := x.fst.snd.fst
  have i := x.fst.snd.snd.fst
  have e := fun j : Carrier F => (charging_parts j).1
  have l := fun j : Carrier F => (charging_parts j).2
  have v := paid_raise (B:=b) z u k i e l
  have j := (paid_boss (B:=b) z u k i e l).thenFixed (Fixed.var.dec (.num 1)) charging_ok
  have y := paid_jot (B:=b) z u k x.snd i e l
  exact ((x.fst.fst.fst.pair v).pair x.fst.snd).pair (paid_jot (B:=b) z u k y j e l)

/-! The physical ascent returns exactly the agenda obtained by annotating the mathematical ascent. It reads a cached first-contact result at every test. -/
def Delivery (a : Data F) (p p' : Tablet F) (q : Index) (k i t : ℕ) (d e : Ids) :=
  Guard.Trace sending sendUp (mobilize a p q k i d) t (mobilize a p' q k i e)

theorem project_stairs (r : Stairs a q k i p t p') (d : Ids) :
    ∃ e, Calls q k i (asOffice a p) (asOffice a p') t d e ∧
      Delivery a p p' q k i t d e := by
  induction r generalizing d with
  | stop h => exact ⟨d,.halt h,.halt h⟩
  | @more u v t g y s ih =>
    let z := asOffice a u
    let c := jot z k (jot z k d i) (boss z k i - 1)
    obtain ⟨e,h,r⟩ := ih c
    refine ⟨e,.more g ?_,.more g r⟩
    rw [Calls,y] at h
    exact h

theorem trace_same {X : Type} {f : X → Bool} {g : X → X} {x y z : X} {r s : ℕ}
    (a : Guard.Trace f g x r y) (b : Guard.Trace f g x s z) : y = z ∧ r = s := by
  induction a generalizing z s with
  | halt h =>
    cases b with
    | halt => exact ⟨rfl,rfl⟩
    | more l _ => exact (Bool.noConfusion (l.symm.trans h))
  | more h _ ih =>
    cases b with
    | halt l => exact (Bool.noConfusion (l.symm.trans h))
    | more _ l => exact ⟨(ih l).1,congrArg Nat.succ (ih l).2⟩

/-! The loop counter comes from the dimension of the input. The bound uses the number of actual parent moves, plus the final check. -/
theorem paid_delivery (h : ∀ i, Delivery (B i) (U i) (U' i) (Q i) (K i) (N i)
      (L₀ i) (D i) (D' i))
    (f : ∀ i, L₀ i ≤ 3*(B i).1.1)
    (e : ∀ i, ((L₀ i:ℝ)+1)*(Look.toll (K i) (U i):ℝ) ≤ T i)
    (p : Paid F x (fun i => mobilize (B i) (U i) (Q i) (K i) (N i) (D i)) T) :
    Paid F x (fun i => (U' i,D' i)) T := by
  have z := Guard.trace_paid (b:=sendUp) charging_ok (fun _ => rfl)
    paid_sending paid_sendUp
    (fun i => mobilize (B i) (U i) (Q i) (K i) (N i) (D i))
    (fun i => mobilize (B i) (U' i) (Q i) (K i) (N i) (D' i)) L₀
    (fun i => 3*(B i).1.1) h f
  have g : Budget T := by
    intro i
    have m : 1 ≤ (Look.toll (K i) (U i):ℝ) := charging_ok
      (mobilize (B i) (U i) (Q i) (K i) (N i) (D i))
    exact (one_le_mul_of_one_le_of_one_le (by simp) m).trans (e i)
  have c := p.fst.fst.fst.fst.fst.thenFixed ((Fixed.num 3).times Fixed.var) g
  exact (p.pair c).seq ((z.fst.fst.snd.pair z.snd).mono e)

/-! Each contact produces its two agenda entries with one charged lookup of the group header. -/
set_option maxHeartbeats 750000 in
theorem paid_notes (b : Paid F x (fun i => dropGrid (B i)) T)
    (u : Paid F x U T) (k : Paid F x K T)
    (d : Paid F x D T) (e : Paid F x D' T) (g : GroupRate U K D T) :
    Paid F x (fun i => notes (asOffice (B i) (U i)) (K i) (D i) (D' i)) T := by
  apply (b.pair (u.pair (k.pair (d.pair e)))).seq
  apply NR53.Tape.paid_fold
    (a:=fun i => (dropGrid (B i),U i,K i,D i,D' i)) (ids:=D) (z:=D')
    (f:=fun i v j => jot (asOffice (B i) (U i)) (K i) v (j-1)) g.2.time g.2.floor
    Paid.input.snd.snd.snd.fst Paid.input.snd.snd.snd.snd g.2.length
  let t := fun j : I × Ids × ℕ => (Look.toll (K j.1) (U j.1):ℝ)
  have h : Budget t := fun j => g.2.floor j.1
  have p := Paid.input (F:=F) (T:=t) (a:=fun j : I × Ids × ℕ =>
    ((dropGrid (B j.1),U j.1,K j.1,D j.1,D' j.1),j.2.1,j.2.2))
  exact paid_jot (I:=I × Ids × ℕ) (B:=fun j => B j.1) (U:=fun j => U j.1)
    (K:=fun j => K j.1) (D:=fun j => j.2.1) (J:=fun j => j.2.2-1) p.fst.fst p.fst.snd.fst p.fst.snd.snd.fst p.snd.fst
    (p.snd.snd.thenFixed (Fixed.var.dec (.num 1)) h)
    (fun _ => Nat.cast_le.mpr (Nat.le_add_left ..))
    (fun _ => Nat.cast_le.mpr (Nat.le_add_right ..))

/-! The reply for the uncorrected axis is charged once outside the repeated ascent, including the matrix width. -/
theorem paid_mobilize (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => dropGrid (B i)) T) (u : Paid F x U T)
    (r : Paid F x V T) (w : Paid F x ℓ T)
    (q : Paid F x Q T) (k : Paid F x K T) (n : Paid F x N T) (d : Paid F x D T)
    (g : Budget T) (e : ∀ i, (bill (U i).1 (ℓ i) (Q i) (N i):ℝ) ≤ T i) :
    Paid F x (fun i => mobilize (B i) (U i) (Q i) (K i) (N i) (D i)) T := by
  have y := n.thenFixed (fixed_unit Fixed.var) g
  have a := paid_ask (B:=B) h b u.fst r w y q n g e
  exact ((b.pair u).pair (k.pair (n.pair a))).pair d

/-! Existing release-list proofs can be used for the very same physical execution by determinism of the annotated trace. -/
theorem agree_stairs (r : Stairs a q k i p t p')
    {z : Office F} (h : Broadcast q k i (asOffice a p) z t d₀ d₁) :
    ∃ e, Delivery a p p' q k i t d₀ e ∧
      d₁ = reports (asOffice a p') q k i e ∧ z = commit (asOffice a p') q k i := by
  obtain ⟨e,b,y⟩ := project_stairs r d₀
  obtain ⟨_,u,v,f,l,g⟩ := h
  have x := (trace_same b f).1
  have j : asOffice a p' = u := congrArg (fun m : Messenger F => m.1.1) x
  have w : e = v := congrArg Prod.snd x
  subst u v
  exact ⟨e,y,g,l⟩

/-! A transaction records only the actual physical trace and the final posting, with its list of identifiers. -/
section
variable {r : Tablet F} {bit : Bool} {W : I → Tablet F}

def Transmission (a : Data F) (p : Tablet F) (q : Index) (k i : ℕ) (bit : Bool)
    (d : Ids) (t : ℕ) (p' : Tablet F) (e : Ids) :=
  t ≤ 3*a.1.1 ∧ ∃ v f, Stairs a q k i p t v ∧ Delivery a p v q k i t d f ∧
    p' = postAt a v q k i bit ∧ e = reports (asOffice a v) q k i f

theorem combine (h : Stairs a q k i p t r) {z : Office F}
    (v : Broadcast q k i (asOffice a p) z t d₀ d₁) (bit : Bool) :
    Transmission a p q k i bit d₀ t (postAt a r q k i bit) d₁ := by
  obtain ⟨e,c,b,_⟩ := agree_stairs h v
  exact ⟨v.1,r,e,h,c,rfl,b⟩

theorem paid_finish (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => dropGrid (B i)) T) (u : Paid F x U T)
    (r : Paid F x V T) (w : Paid F x ℓ T)
    (q : Paid F x Q T) (k : Paid F x K T) (n : Paid F x N T) (a : Paid F x A₀ T)
    (d : Paid F x D T) (l : ∀ i, 1 ≤ K i)
    (e : ∀ i, (postRate (U i) (Q i) (K i) (N i) (ℓ i):ℝ) ≤ T i)
    (m : ∀ i, (OrderTree.Log.placeCost (insertion (U i) (N i) (A₀ i)):ℝ) ≤ T i) :
    Paid F x (fun i => (postAt (B i) (U i) (Q i) (K i) (N i) (A₀ i),
      reports (asOffice (B i) (U i)) (Q i) (K i) (N i) (D i))) T := by
  have c := post_groups B l e
  have v (i) := post_parts (U i) (Q i) (K i) (N i) (ℓ i)
  have y := paid_corrected (B:=B) h b u r w k n
    (fun i => (Nat.cast_le.mpr (v i).2.1).trans (e i)) c.1.height
  have z := paid_contacts (B:=B) (K:=K) h b u r w q n y c.1.time
    (fun i => (Nat.cast_le.mpr (v i).2.2).trans (e i))
  exact (paid_postAt h b u r w q k n a l e m).pair (paid_notes (B:=B) b u k z d c)

/-! The charged program obtains the parent count by iteration from a dimension bound. The stopping time and the result are not caller inputs. -/
theorem paid_transmit (g : ∀ i, Transmission (B i) (U i) (Q i) (K i) (N i)
      (A₀ i) (D i) (L₀ i) (U' i) (D' i))
    (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => dropGrid (B i)) T) (u : Paid F x U T)
    (r : Paid F x V T) (w : Paid F x ℓ T)
    (q : Paid F x Q T) (k : Paid F x K T) (n : Paid F x N T) (a : Paid F x A₀ T)
    (d : Paid F x D T) (l : ∀ i, 1 ≤ K i)
    (e : ∀ i, (postRate (U i) (Q i) (K i) (N i) (ℓ i):ℝ) ≤ T i)
    (m : ∀ i, (OrderTree.Log.placeCost (insertion (U i) (N i) (A₀ i)):ℝ) ≤ T i)
    (v : ∀ i, ((L₀ i:ℝ)+1)*(Look.toll (K i) (U i):ℝ) ≤ T i) :
    Paid F x (fun i => (U' i,D' i)) T := by
  choose z f t j y o using fun i => (g i).2
  have v₀ (i) := (post_parts (U i) (Q i) (K i) (N i) (ℓ i)).2.2
  have p := paid_mobilize (B:=B) h b u r w q k n d (post_groups B l e).1.time
    (fun i => (Nat.cast_le.mpr (v₀ i)).trans (e i))
  have c := paid_delivery j (fun i => (g i).1) v p
  have e₀ (i) : (postRate (z i) (Q i) (K i) (N i) (ℓ i):ℝ) ≤ T i := by
    unfold postRate;rw [(t i).fixed.1];exact e i
  have m₀ (i) : (OrderTree.Log.placeCost (insertion (z i) (N i) (A₀ i)):ℝ) ≤ T i := by
    unfold insertion;rw [(t i).fixed.1];exact m i
  exact (paid_finish h b c.fst r w q k n a c.snd l e₀ m₀).congr
    (fun i => Prod.ext (y i).symm (o i).symm)

end

end

end NR53.Reserve.Splice
