import GMP.Plugs.Select
import GMP.Panels.Decoder.Run

/-!
# Filling one cofactor slot

The extraction procedure receives a raw position, the bud name
and the level. It returns the original labels on the interior
part of that position's search path. The decoder reads that
array and the immutable initial tree.
-/

namespace GMP.Plugs

open GMP.Search GMP.Trail GMP.Panels GMP.Panels.Commit GMP.Cost GMP.Near.Fixed GMP.Shell
open GMP.Structures.Generation

variable {k m n j c d : ℕ} {L : Library} {A : Array Meta}

abbrev Get (W : Type) := Routine Bit (W × ℕ × ℕ × ℕ) (W × Array ℕ)
abbrev Info := (ℕ × ℕ) × (Array Tree.Row × Tour.Points) × Directory
abbrev Source (W : Type) := Info × W
abbrev Job := ℕ × ℕ × ℕ

def plan (z : Directory × Spot) : Bool × Job :=
  let a := Meta.readAt z.1.2 z.2.2
  let x := exitName a
  (preload a z.2,x,a.shell,(packet (z.1.1.1,x)).2.2.2.1)

def planCode : Formula Bit plan := by fixed_formula

variable {W : Type} (g : Get W)

def runAt (z : Source W × Job) : Run (Source W × Units) :=
  Cost.bind (frame g.run ((z.1.1,z.2.2),z.1.2,z.2)) fun v =>
  let env := v.1.1
  let grid := env.2.2
  Cost.bind (frame Decoder.run (((env.1,grid.2),v.2.1),
    (env.1,v.1.2),(env.2.1,grid.1,v.2.2))) fun u =>
  Cost.bind (restrictCode.run (u.1.1.1,u.2.2.2)) fun p =>
  let data := u.2.1
  ret (((u.1.1.1,data.1,data.2.1,u.1.1.2),u.1.2),p)

theorem runAt_checked : Checked Bit (runAt g) := by
  certify_cost [g.checked,Decoder.run_checked,restrictCode.check]

def primeOne (z : Source W × Spot) : Run (Source W × Units) :=
  Cost.bind (planCode.run (z.1.1.2.2,z.2)) fun q =>
  branch (ret q.1) (fun _ => runAt g (z.1,q.2)) (fun _ => ret (z.1,0,0))

theorem primeOne_checked : Checked Bit (primeOne g) := by
  certify_cost [planCode.check,runAt_checked g]

theorem runAt_eq (w : W) (n m : ℕ) (d : Array Tree.Row × Tour.Points)
    (L : Library) (A : Array Meta) (u : Job) :
    let v := g.run (w,u)
    let y := Decoder.run (((n,m),u.2),(d,L,v.1.2))
    let p := restrictCode.run ((n,m),y.1.2.2)
    runAt g ((((n,m),d,L,A),w),u) =
      (((((n,m),y.1.1.1,y.1.1.2.1,A),v.1.1),p.1),v.2+(y.2+(p.2+1)+1)+1) := by
  simp only [runAt,Cost.bind,Cost.frame,ret,Nat.add_zero]

end GMP.Plugs

/-!
# A scheduled exit has the required data for the sparse decoder
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {q : Option (Node n m)} {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

def Extracts (get : Plugs.Get W) (w : W) (c : ℕ) :=
  ∀ (J : h.Peak) j x, h.scanned J j x →
    let v := get.run (w,num x,h.topID J,h.level x)
    v.1.1 = w ∧ Decoder.Recorded (h.active J.val x) v.1.2 ∧
      v.2 ≤ c*(j+1)*(Time.width (Tree.capacity n m)+1)

theorem recorded_scanned (sc : h.scanned J j x)
    (recX : Decoder.Recorded (h.active J.val x) X) :
    Decoder.Recorded (h.active J.val x ∩ h.pairs J.val) X ∧ X.size = j := by
  obtain ⟨E,_⟩ := recX.schedule
  have range : univ.image E.id = h.active J.val x := by
    ext y
    rw [E.all,mem_image]
    simp
  have count := congrArg Finset.card range
  rw [card_image_of_injective _ E.inj,card_univ,Fintype.card_fin,
    h.active_size (h.peak J) sc.1,sc.2.2] at count
  rw [inter_eq_left.mpr (h.active_sub (h.peak J) sc.1)]
  exact ⟨recX,by omega⟩

theorem locate_scan (eq : (h.word r).kind = 3) :
    ∃ (J : h.Peak) (j : ℕ) (x : Node n m)
      (live : h.present (.inl J) j) (sc : h.scanned J j x),
      h.unpack r = some (.inr ⟨.inl J,j,some x,live,sc⟩) := by
  obtain ⟨J,j,⟨q,copy,e,live⟩⟩ := h.shell_at eq.ge
  have read := (congrArg h.unpack e).symm.trans (h.loc_read live copy)
  rcases q with _|x
  · rw [h.word_of read,h.record_kind] at eq
    cases eq
  exact ⟨J,j,x,live.1,copy,read⟩

theorem job_at (lib : Valid h L) (live : h.present (.inl J) j)
    (sc : h.scanned J j x)
    (read : h.unpack r = some (.inr ⟨.inl J,j,some x,live,sc⟩)) :
    Plugs.plan ((L,h.pack.1.1),true,r.val) = (true,num x,h.topID J,h.level x) := by
  rw [Plugs.plan,show readAt h.pack.1.1 r.val = h.word r from rfl,
    h.word_of read,info,record,h.shell_record]
  obtain ⟨_,name,kind⟩ := Plugs.ordered 3 (if j = 1 then h.topID J else 0)
    (2*k+2-(h.birth (.inl J)+j)) (num x) (h.birth (.inl J)+j)
    (h.topID J) j (GMP.Shell.Meta.firstId (h.zeroSlot J j))
  have key := (ordered_props 3 (if j = 1 then h.topID J else 0)
    (2*k+2-(h.birth (.inl J)+j)) (num x) (h.birth (.inl J)+j)
    (h.topID J) j (GMP.Shell.Meta.firstId (h.zeroSlot J j))).2.2.2.1
  simp only [Plugs.preload,name,kind,key,lib.source,packet_at]
  rfl

end GMP.Panels.FrozenChart

/-!
# Charging the sparse traversal and the decoder to one fixed position
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {q : Option (Node n m)} {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

attribute [local irreducible] pack

def stems (L : Library) (R : Array Tree.Row) (P : Tour.Points) (w : W) : Plugs.Source W :=
  (((n,m),(R,P),L,h.pack.1.1),w)

def scanWork (j price : ℕ) := price * (j+1) * (Time.width (Tree.capacity n m)+1)

theorem prepared_at (lib : Valid h L) (base : Tree.Chart G s R)
    (order : Tour.Realizes G (Refresh.onTree s h.roots) rot (Tour.rankAt P))
    (active : h.Extracts get w₀ c)
    (out : Decoder.OutsideBound c₁') (proj : Decoder.ProjectBound c₂')
    {b₀ : ℕ} (cap : ∀ a, (restrictCode.run a).2 ≤ b₀)
    (live : h.present (.inl J) j) (sc : h.scanned J j x) :
    let D := h.stems L R P w₀
    let y := runAt get (D,num x,h.topID J,h.level x)
    y.1.1 = D ∧ h.Shows y.1.2 (h.stencil (h.exitAt J j x true)) ∧
      y.2 ≤ scanWork (n := n) (m := m) j (c + (50501+2*c₁'+4*c₂')) + b₀ + 3 := by
  obtain ⟨back,saved,paid⟩ := active J j x sc
  obtain ⟨record,size⟩ := h.recorded_scanned sc saved
  obtain ⟨hit,free⟩ := h.visible_iff.mp (h.source_weight sc)
  obtain ⟨same,_,val,time⟩ := Decoder.run_spec out proj lib base order
    (h.peak J).1 record (h.projection hit).2.2 free
  have key : h.CutId J.val = h.topID J := by
    rw [CutId,Search.Cuts.Family.cid,ite_eq_left (h.peak J).2]
    rfl
  rw [key,h.level_of_scan sc] at same val time
  rw [size] at time
  dsimp only [stems]
  rw [runAt_eq]
  dsimp only
  rw [same,back,restrictCode.value]
  refine ⟨rfl,h.real_output lib.lineage sc live.2.1 _ val,?_⟩
  have lim := cap ((n,m),(Decoder.run (((n,m),h.topID J,h.level x),
    ((R,P),L,(get.run (w₀,num x,h.topID J,h.level x)).1.2))).1.2.2)
  rw [scanWork,Nat.add_mul,Nat.add_mul]
  omega

end GMP.Panels.FrozenChart

/-!
# Executions on a decoding request and on an ordinary request
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {q : Option (Node n m)} {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

theorem decode_step (lib : Valid h L) (v : Array Tree.Row) (P : Tour.Points)
    (get : Get W) (s : W) (real : o.1 = true)
    (live : h.present (.inl J) j) (sc : h.scanned J j x)
    (read : h.unpack o.2 = some (.inr ⟨.inl J,j,some x,live,sc⟩)) :
    let D := h.stems L v P s
    let y := runAt get (D,num x,h.topID J,h.level x)
    primeOne get (D,address o) = (y.1,(planCode.run ((L,h.pack.1.1),address o)).2+(y.2+1)+1) := by
  have plan : Plugs.plan ((L,h.pack.1.1),address o) = (true,num x,h.topID J,h.level x) := by
    rw [address,real]
    exact h.job_at lib live sc read
  simp only [primeOne,Cost.bind,branch,planCode.value,stems,plan,ret,ite_true,zero_add]
  
theorem skip_step (L : Library) (v : Array Tree.Row) (P : Tour.Points)
    (get : Get W) (s : W) (cold : ¬ (o.1 = true ∧ (h.word o.2).kind = 3)) :
    let D := h.stems L v P s
    primeOne get (D,address o) = ((D,0,0),(planCode.run ((L,h.pack.1.1),address o)).2+(0+1)+1) := by
  have skipped : (Plugs.plan ((L,h.pack.1.1),address o)).1 = false := by
    apply Bool.eq_false_iff.mpr
    exact fun v => cold (by
      change (o.1 && decide ((h.word o.2).kind = 3)) = true at v
      simpa using v)
  simp only [primeOne,Cost.bind,branch,planCode.value,stems,skipped,ret,
    Bool.false_eq_true,ite_false,zero_add]

end GMP.Panels.FrozenChart

/-!
# The bound for one slot, including the no-decoding branch
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {q : Option (Node n m)} {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

attribute [local irreducible] pack primeOne runAt

def allowanceAt (k n m price : ℕ) :=
  price*(Time.width (Tree.capacity n m)+1)*(k+1)

theorem setup_arithmetic {a b c j k late fee early w : ℕ}
    (init : early ≤ a) (cap : late ≤ c*(j+1)*(w+1)+b+3)
    (grade : j ≤ 2*k+1) (bill : fee = early+(late+1)+1) :
    fee ≤ (a+b+5+2*c)*(w+1)*(k+1) := by
  have h := Nat.mul_le_mul_right (w+1)
    (Nat.mul_le_mul_left c (show j+1 ≤ 2*(k+1) by omega))
  ring_nf at h cap ⊢
  omega

theorem inactive_arithmetic {a b c k early w : ℕ} (init : early ≤ a) :
    early+(0+1)+1 ≤ (a+b+5+2*c)*(w+1)*(k+1) := by
  ring_nf
  omega

theorem scheduled_at (lib : Valid h L) (base : Tree.Chart G s R)
    (order : Tour.Realizes G (Refresh.onTree s h.roots) rot (Tour.rankAt P))
    (active : h.Extracts get w₀ c)
    (out : Decoder.OutsideBound c₁') (proj : Decoder.ProjectBound c₂')
    {a₀ b₀ : ℕ} (fee : ∀ a, (planCode.run a).2 ≤ a₀)
    (cap : ∀ a, (restrictCode.run a).2 ≤ b₀)
    (o : Flag n m) :
    let D := h.stems L R P w₀
    let y := primeOne get (D,address o)
    y.1.1 = D ∧ h.Scheduled o y.1.2 ∧
      y.2 ≤ allowanceAt k n m (a₀+b₀+5+2*(c+(50501+2*c₁'+4*c₂'))) := by
  have init := fee ((L,h.pack.1.1),address o)
  refine ⟨?_,?_,?_⟩
  · by_cases warm : o.1 = true ∧ (h.word o.2).kind = 3
    · obtain ⟨J,j,x,t₀,sc,read⟩ := h.locate_scan warm.2
      rw [h.decode_step lib R P get w₀ warm.1 t₀ sc read]
      exact (h.prepared_at lib base order active out proj cap t₀ sc).1
    rw [h.skip_step L R P get w₀ warm]
  · intro real J j x t₀ sc read
    rw [h.decode_step lib R P get w₀ real t₀ sc read]
    exact (h.prepared_at lib base order active out proj cap t₀ sc).2.1
  by_cases warm : o.1 = true ∧ (h.word o.2).kind = 3
  · obtain ⟨J,j,x,t₀,sc,read⟩ := h.locate_scan warm.2
    have len : j ≤ 2*k+1 := by
      have p := (h.extent t₀).2
      omega
    have y := (h.prepared_at lib base order active out proj cap t₀ sc).2.2
    unfold scanWork at y
    rw [h.decode_step lib R P get w₀ warm.1 t₀ sc read]
    exact setup_arithmetic init y len rfl
  rw [h.skip_step L R P get w₀ warm]
  exact inactive_arithmetic init

end GMP.Panels.FrozenChart

/-!
# Preparing a face

Run the same single-slot procedure on the three fixed addresses,
threading the original search archive and the two immutable tables.
-/

namespace GMP.Plugs

open GMP.Search GMP.Trail GMP.Panels GMP.Panels.Commit GMP.Cost GMP.Near.Fixed GMP.Shell
open GMP.Structures.Generation

variable {k m n j c d : ℕ} {L : Library} {A : Array Meta}

variable {W : Type} (get : Get W)

abbrev State (W : Type) := Source W × Cache

def three (z : State W × Face Spot) : Run (State W) :=
  Cost.bind (frame (primeOne get) (z.2.2.2,z.1.1,z.2.2.2.1)) fun a =>
  Cost.bind (frame (primeOne get) ((a.1,a.2.2),a.2.1,a.1.2.1)) fun b =>
  Cost.bind (frame (primeOne get) ((b.1,b.2.2),b.2.1,b.1.1.2.2)) fun v =>
  let pos := v.1.1.1
  ret (v.2.1,(pos.1,v.1.1.2),(pos.2.1,v.1.2),v.2.2)

theorem three_checked : Checked Bit (three get) := by certify_cost [primeOne_checked get]

theorem three_eq (v : Source W) (f : Face Spot) (r : Cache)
    (u : (primeOne get (v,f.2.2.1)).1.1 = v)
    (w : (primeOne get (v,f.2.2.2.1)).1.1 = v)
    (x : (primeOne get (v,f.2.2.2.2)).1.1 = v) :
    let p := f.2.2
    let a := primeOne get (v,p.1)
    let b := primeOne get (v,p.2.1)
    let c := primeOne get (v,p.2.2)
    three get ((v,r),f) =
      ((v,(p.1,a.1.2),(p.2.1,b.1.2),c.1.2),a.2+(b.2+(c.2+1)+1)+1) := by
  simp only [three,Cost.bind,frame,ret,Nat.add_zero,u,w,x]

end GMP.Plugs

/-!
# A uniform preparation cost

The bound is linear in the number of depths and in the width
of the initial tour indices. It is independent of the number
of rows in the list being searched.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {q : Option (Node n m)} {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

attribute [local irreducible] primeOne three

def batchWidth (n m : ℕ) := Time.width (Tree.capacity n m)+1

def ReadyToRead (get : Get W) (v : Plugs.Source W) (d : ℕ) :=
  ∀ o : Flag n m,
    let y := primeOne get (v,address o)
    y.1.1 = v ∧ h.Scheduled o y.1.2 ∧ y.2 ≤ d*(k+1)

def Prepared (get : Get W) (v : Plugs.Source W) (d : ℕ) :=
  ∀ (f : Commit.Face (Flag n m)) r,
    let z := three get ((v,r),Commit.Face.recode address f)
    z.1.1 = v ∧ h.Cached f z.1.2 ∧ z.2 ≤ d*(k+1)

theorem three_slots {u : Plugs.Source W} (ok : h.ReadyToRead get u c) :
    h.Prepared get u (3*c+3) := by
  rintro ⟨l,f,x,y,z⟩ r
  obtain ⟨sx,qx,tx⟩ := ok x
  obtain ⟨sy,qy,ty⟩ := ok y
  obtain ⟨sz,qz,tz⟩ := ok z
  rw [three_eq get u (Commit.Face.recode address (l,f,x,y,z)) r sx sy sz]
  refine ⟨rfl,h.cached_slots (u₁ := x) (u₂ := y) (u₃ := z) qx qy qz l f,?_⟩
  dsimp only [Commit.Face.recode]
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

theorem preparation_price (c : ℕ) :
    ∃ d, ∀ {W : Type} {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
      {h : FrozenChart G s t k a} {get : Get W} {w₀ : W}
      {L : Library} {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ},
      Valid h L → Tree.Chart G s R →
      Tour.Realizes G (Refresh.onTree s h.roots) rot (Tour.rankAt P) →
      h.Extracts get w₀ c → h.Prepared get (h.stems L R P w₀) (d * batchWidth n m) := by
  obtain ⟨u,out⟩ := Trail.outside_price
  obtain ⟨v,proj⟩ := Trail.project_price
  obtain ⟨a₀,cost⟩ := planCode.bounded
  obtain ⟨b₀,bound⟩ := restrictCode.bounded
  let price := a₀+b₀+5+2*(c+(50501+2*u+4*v))
  refine ⟨3*price+3,?_⟩
  intro W n m k G s t a h get w L R P rot lib base order active
  have slots : h.ReadyToRead get (h.stems L R P w) (price*batchWidth n m) :=
    h.scheduled_at lib base order active out proj cost bound
  intro f r
  obtain ⟨same,done,pay⟩ := h.three_slots slots f r
  refine ⟨same,done,pay.trans (Nat.mul_le_mul_right _ ?_)⟩
  rw [Nat.add_mul (3*price) 3,Nat.mul_assoc 3 price]
  have : 0 < batchWidth n m := Nat.succ_pos _
  omega

end GMP.Panels.FrozenChart
