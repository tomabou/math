import GMP.Panels.Thick.Census

/-!
# Reading and evaluating the head of a group

Slots other than the last need no work beyond their metadata.
The current head of a shell gives the required base point of
the exposure query. Processing cost is linear in the number of
printed original positions up to the common logarithmic factor.
-/

namespace GMP.Panels.Thick.Census

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Offering GMP.Panels.FrozenChart.Scene.Day GMP.Queries.Tracks
variable {A : Axis.Tape} {r₀ s₀ : ℕ} {u₀ v₀ : h.Tile} {q₀ : Delta.Room W}


abbrev Screen := (Array Shell.Meta × Commit.Ledger) × ℕ × Axis.Tape
abbrev Job := ℕ × ℕ × ℕ

def screen (h : FrozenChart G s t k a) (L : Commit.Ledger) (A : Axis.Tape) : Screen :=
  ((h.pack.1.1,L),k,A)

def sort (r : ℕ) (d : Shell.Meta) (u : Commit.Terminal) : Job :=
  if d.kind = 2 then (2,r/2,0)
  else if d.kind = 1 then (1,r/2,0)
  else if d.step = u.1 then (3,u.2.1/2,d.shell)
  else (0,0,0)

def ticket (z : Screen × ℕ) :=
  let r := read z.1.2.1 z.1.2.2 z.2
  let d := Shell.Meta.readAt z.1.1.1 r
  sort r d (terminal z.1.1.2 d.shell)

def ticketCode : Formula Bit ticket := by
  unfold ticket read access sort stride terminal Shell.Meta.readAt Shell.Meta.kind
    Shell.Meta.step Shell.Meta.shell
  fixed_formula [Axis.code]

noncomputable def lodge (J : h.Peak) (busy : 0 < B.count (.inl J)) : Job :=
  (3,num (B.anchor J busy),h.topID J)

noncomputable def job (B : h.Bag) : Stamp h → Job
  | .inl z => (2,num (unitRow m (2*m+n) z),0)
  | .inr (.inr p,_) => (1,2*p.val.val+1,0)
  | .inr (.inl J,i) => if i = B.count (.inl J) then
      (if m : 0 < B.count (.inl J) then lodge J m else (0,0,0))
    else (0,0,0)

variable {U : Commit.Ledger} {v : h.Tile} {w : Stamp h}

theorem command (old : B.LedgerOK true U) (loc : h.unpack r = some v) :
    sort r.val (h.word r) (terminal U (h.word r).shell) = job B (markOf h v) := by
  have half : r.val/2 = h.slotId v := by
    have eq := (h.unpack_iff.mp loc).2
    exact (congrArg (fun x : Row n m => x.val/2) eq.symm).trans (h.quotient _ _)
  rw [sort,half,h.word_of loc,h.record_kind]
  rcases v with z|⟨J|p,j,q,live,other⟩
  · rfl
  · have e : (h.info (.inr ⟨.inl J,j,q,live,other⟩)).shell = h.topID J := by
      cases q <;> simp only [FrozenChart.info,FrozenChart.record,h.shell_record,GMP.Shell.Layout.ordered] <;>
        split <;> rfl
    have f : (h.info (.inr ⟨.inl J,j,q,live,other⟩)).step = j := by
      cases q <;> simp only [FrozenChart.info,FrozenChart.record,h.shell_record,GMP.Shell.Layout.ordered] <;>
        split <;> rfl
    rw [e,f,old.count]
    have hi : 3 ≤ h.species (.inr ⟨.inl J,j,q,live,other⟩) := by cases q <;> simp [species]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),markOf,job]
    dsimp only
    split
    · rename_i same
      have busy : 0 < B.count (.inl J) := live.2.1.trans_eq same
      rw [dite_eq_left busy,old.name J busy,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      rfl
    rfl
  rfl

theorem ticket_eq (old : B.LedgerOK true U) (u : Marked h (read k A i) w) :
    ticket (screen h U A,i) = job B w := by
  obtain ⟨r,eq,v,m,rfl⟩ := u
  unfold ticket screen
  dsimp only
  rw [eq]
  exact command old m

end GMP.Panels.Thick.Census

namespace GMP.Panels.Thick.Census

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation
open GMP.Panels.Thick.Offering
variable {W : Type} {get : Shelf.Get W}


def count (u : Job) := if u.1 = 2 then 1 else if u.1 = 1 then 2 else 0

def tiny (u : Job) := (count u,Offering.blank u.2.1,Offering.blank (u.2.1+1))
def tinyCode : Formula Bit tiny := by
  unfold tiny count Offering.blank noneHere
  fixed_formula

def copy (z : ℕ × Entry × Entry) : Run Offering.Roll :=
  Cost.bind (Cost.extend z z.1 z.2.1) fun v => Cost.write v.2 1 v.1.2.2

def short (u : Job) : Run Offering.Roll := Cost.bind (tinyCode.run u) copy

theorem checkedCopy : Checked Bit copy := by
  certify_cost [scalarEntry]

theorem checkedShort : Checked Bit short :=
  .pipe (.observe tinyCode.check) checkedCopy

theorem short_spec (u : Job) :
    (short u).1 = if u.1 = 2 then root u.2.1 else if u.1 = 1 then loose u.2.1 else #[] := by
  rw [short,bind_val,tinyCode.value,tiny,count]
  split
  · rfl
  split <;> rfl

theorem short_time : ∃ c, ∀ u, (short u).2 ≤ c := by
  obtain ⟨c,e⟩ := tinyCode.bounded
  refine ⟨c+12,fun u => ?_⟩
  simp only [short,Cost.bind,tinyCode.value,copy,Cost.extend,Cost.alloc,Cost.write,tiny,count]
  have := e u
  split_ifs <;> omega

end GMP.Panels.Thick.Census

namespace GMP.Panels.Thick.Census

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation
open GMP.Panels.Thick.Offering
variable {W : Type} {get : Shelf.Get W}


abbrev Host := Start × Sparse × Plugs.Info
abbrev Stage (W : Type) := Host × W
abbrev Loader (W : Type) := (Stage W × Job) × ℕ

def known (v : Stage W × Job) := age v.1.1.2.2.2.2.1.1 v.2.2.1
def knownCode (W : Type) : Formula Bit (known (W := W)) :=
  Formula.focus (h := fun z : Stage W × Job => (z.1.1.2.2.2.2.1.1,z.2.2.1))
    (by certify_cost) ageCode

def needed (v : Loader W) := (v.1.1.2,v.1.2.2.1,v.1.2.2.2,v.2)

def collect (get : Shelf.Get W) (v : Loader W) : Run (Loader W × Array ℕ) :=
  let r := frame get.run ((v.1.1.1,v.1.2,v.2),needed v)
  (((((r.1.1.1,r.1.2.1),r.1.1.2.1),r.1.1.2.2),r.1.2.2),r.2)

theorem checkedCollect (get : Shelf.Get W) : Checked Bit (collect get) := by
  unfold collect needed
  certify_cost [get.checked]

def offer (z : Loader W × Array ℕ) : (W × Array Shell.Meta) × Send :=
  let t := z.1.1.1.1
  let job := z.1.1.2
  let info := t.2.2
  let arg := ((info.1,job.2.2,z.1.2),info.2.1,info.2.2.1,z.2)
  ((z.1.1.1.2,info.2.2.2),(t.1,arg),t.2.1,job.2.1)

def reload (z : (W × Array Shell.Meta) × Send × Offering.Roll) : Stage W × Offering.Roll :=
  let t := z.2.1
  let r := t.1.2
  (((t.1.1,t.2.1,r.1.1,r.2.1,r.2.2.1,z.1.2),z.1.1),z.2.2)

def execute (v : Loader W × Array ℕ) : Run (Stage W × Offering.Roll) :=
  let z := frame blast (offer v)
  (reload z.1,z.2)

theorem checkedExecute (W : Type) : Checked Bit (execute (W := W)) :=
  .output (.input (p := offer) (by unfold offer;certify_cost) (.frame checkedBlast))
    (q := reload) (by unfold reload;certify_cost)

def long (get : Shelf.Get W) (z : Stage W × Job) : Run (Stage W × Offering.Roll) :=
  Cost.bind ((knownCode W).run z) fun u =>
  Cost.bind (collect get (z,u)) execute

attribute [local irreducible] collect execute knownCode

theorem checkedLong (get : Shelf.Get W) : Checked Bit (long get) :=
  .bind (q := fun v : Loader W => Cost.bind (collect get v) execute)
    (knownCode W).check (Checked.pipe (p := collect get) (q := execute)
      (checkedCollect get) (Census.checkedExecute W))

def dispatch (get : Shelf.Get W) (z : Stage W × Job) : Run (Stage W × Offering.Roll) :=
  Cost.branch (Cost.eq z.2.1 3) (fun _ => long get z) (fun _ => frame short z)

theorem checkedDispatch (get : Shelf.Get W) : Checked Bit (dispatch get) :=
  .branch (b := fun z : Stage W × Job => Cost.eq z.2.1 3) (by certify_cost) (checkedLong get) (.frame checkedShort)

end GMP.Panels.Thick.Census

namespace GMP.Panels.Thick.Census

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation
open GMP.Panels.Thick.Offering
variable {W : Type} {get : Shelf.Get W}


variable {z : Stage W × Job} {A : Array ℕ}

attribute [local irreducible] short blast knownCode

theorem dispatch_small (get : Shelf.Get W) (off : z.2.1 ≠ 3) :
    (dispatch get z).1 = (z.1,(short z.2).1) ∧
    (dispatch get z).2 = (short z.2).2 + 2 := by
  simp only [dispatch,Cost.branch,Cost.eq,decide_eq_false off,Bool.false_eq_true,ite_false,frame]
  exact ⟨trivial,by omega⟩

def loaded (z : Stage W × Job) : Loader W := (z,known z)

theorem collect_exact (e : (get.run (needed (loaded z))).1 = (z.1.2,A)) :
    (collect get (loaded z)).1 = (loaded z,A) ∧
    (collect get (loaded z)).2 = (get.run (needed (loaded z))).2 := by
  simp only [Census.collect,frame,e]
  exact ⟨rfl,trivial⟩

theorem execute_exact (z : Stage W × Job) (A : Array ℕ)
    (e : (blast (offer (loaded z,A)).2).1.1 = (offer (loaded z,A)).2) :
    (execute (loaded z,A)).1 = (z.1,(blast (offer (loaded z,A)).2).1.2) ∧
    (execute (loaded z,A)).2 = (blast (offer (loaded z,A)).2).2 := by
  simp only [Census.execute,frame,reload,e]
  exact ⟨rfl,trivial⟩

theorem dispatch_big (on : z.2.1 = 3)
    (take : (get.run (needed (loaded z))).1 = (z.1.2,A))
    (give : (blast (offer (loaded z,A)).2).1.1 = (offer (loaded z,A)).2) :
    (dispatch get z).1 = (z.1,(blast (offer (loaded z,A)).2).1.2) ∧
    (dispatch get z).2 = ((knownCode W).run z).2 + (get.run (needed (loaded z))).2 +
      (blast (offer (loaded z,A)).2).2 + 4 := by
  obtain ⟨ca,cb⟩ := collect_exact take
  obtain ⟨da,db⟩ := execute_exact z A give
  unfold loaded at *
  simp only [dispatch,Cost.branch,Cost.eq,on,decide_true,ite_true,long,Cost.bind,
    (knownCode W).value,ca,cb,da,db]
  exact ⟨trivial,by omega⟩

end GMP.Panels.Thick.Census

namespace GMP.Panels.Thick.Census

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Offering GMP.Panels.FrozenChart.Scene.Day GMP.Queries.Tracks
variable {A : Axis.Tape} {r₀ s₀ : ℕ} {u₀ v₀ : h.Tile} {q₀ : Delta.Room W}
variable {J₀ : h.Peak} {busy : 0 < B.count (.inl J)}
  {D₀ : Navigation.Atlas} {p₁ : Fin m} {e₁ : Stamp h} {U : Commit.Ledger}
  {X : Array ℕ} {fee cost : ℕ → ℕ}
open GMP.Near.Micro



def stage (h : FrozenChart G s t k a) (L : Library) (P : Tour.Points)
    (w : W) (D : Navigation.Atlas) : Stage W :=
  (((D.1,D.2.1),D.2.2.2,((n,m),(a.rows,P),L,h.pack.1.1)),w)

theorem chosen_size (recX : Decoder.Recorded Q X) : X.size = Q.card := by
  have eq : X.toList.toFinset = Q.image Fin.val := by
    ext i
    rw [List.mem_toFinset,recX.2,mem_image]
  rw [← Array.length_toList,← List.toFinset_card_of_nodup recX.1,eq,
    card_image_of_injective _ Fin.val_injective]

theorem active_set (busy : 0 < B.count (.inl J)) :
    h.active J.val (B.anchor J busy) = B.proposal ∩ h.pairs J.val :=
  (B.anchor_at busy).symm.trans (h.peak_part _ _)

theorem at_anchor (busy : 0 < B.count (.inl J)) :
    h.level (B.anchor J busy) = h.target J.val B.proposal :=
  (h.projection (h.visible_iff.mp (B.head_visible busy)).1).1

theorem from_archive (busy : 0 < B.count (.inl J))
    (kn : Shelf.Knows h ask w₀ c₀) :
    let u := (w₀,num (B.anchor J busy),h.topID J,h.level (B.anchor J busy))
    ∃ X, (ask.run u).1 = (w₀,X) ∧ X.size = B.count (.inl J) ∧
      Decoder.Recorded (B.proposal ∩ h.pairs J.val) X ∧
      (ask.run u).2 ≤ c₀*(X.size+1)*(Time.width (Tree.capacity n m)+1) := by
  obtain ⟨X,eq,read,fee⟩ := kn _ _ _ (B.scanned_anchor busy)
  rw [active_set busy] at read
  have len : X.size = B.count (.inl J) := by rw [B.count_at,h.peak_part,chosen_size read]
  exact ⟨X,eq,len,read,by rw [len];exact fee⟩

theorem known_eq (busy : 0 < B.count (.inl J)) (lib : Valid h L) :
    known (stage h L P w₀ D₀,lodge J busy) = h.level (B.anchor J busy) := by
  change Navigation.age L.1 (num (B.anchor J busy)) = _
  rw [lib.source,Navigation.age_at]

theorem call_eq (busy : 0 < B.count (.inl J)) (lib : Valid h L) :
    needed (loaded (stage h L P w₀ D₀,lodge J busy)) =
      (w₀,num (B.anchor J busy),h.topID J,h.level (B.anchor J busy)) := by
  rw [loaded,known_eq busy lib];rfl

theorem send_eq (busy : 0 < B.count (.inl J)) (lib : Valid h L)
    (bar : Navigation.Built h D₀) (X : Array ℕ) :
    (offer (loaded (stage h L P w₀ D₀,lodge J busy),X)).2 =
      (Navigation.submit (Navigation.header n m,D₀.2.1) h L P J.val B.proposal X,
        D₀.2.2.2,num (B.anchor J busy)) := by
  rw [loaded,known_eq busy lib,at_anchor busy]
  change ((D₀.1,D₀.2.1),((n,m),h.topID J,h.target J.val B.proposal),(a.rows,P),L,X) |> fun a =>
    (a,D₀.2.2.2,num (B.anchor J busy)) = _
  rw [bar.init,← id_eq J];rfl

end GMP.Panels.Thick.Census

namespace GMP.Panels.Thick.Census

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Offering GMP.Panels.FrozenChart.Scene.Day GMP.Queries.Tracks
variable {A : Axis.Tape} {r₀ s₀ : ℕ} {u₀ v₀ : h.Tile} {q₀ : Delta.Room W}
variable {J₀ : h.Peak} {busy : 0 < B.count (.inl J)}
  {D₀ : Navigation.Atlas} {p₁ : Fin m} {e₁ : Stamp h} {U : Commit.Ledger}
  {X : Array ℕ} {fee cost : ℕ → ℕ}
open GMP.Near.Micro



def Returned (B : h.Bag) (stamp : Stamp h) (base : Stage W)
    (r : Run (Stage W × Offering.Roll)) (fee : ℕ) :=
  r.1.1 = base ∧ Delivery B stamp r.1.2.toList ∧ r.2 ≤ fee * (r.1.2.size + 1)

theorem joined_cost {x u y v l q a b e c : ℕ} (left : x ≤ a)
    (pick : y ≤ b*(l+1)*(u+1)) (height : u ≤ v)
    (child : q ≤ c*(l+1)) (many : l ≤ e) :
    x + y + q + 4 ≤ (a+b*(v+1)+c+4)*(e+1) := by
  have yn : y ≤ b*(v+1)*(e+1) := by
    rw [Nat.mul_right_comm]
    exact pick.trans (Nat.mul_le_mul (Nat.mul_le_mul_left b (Nat.succ_le_succ many))
      (Nat.succ_le_succ height))
  have qn : q ≤ c*(e+1) := child.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ many))
  have xn : a ≤ a*(e+1) := by rw [Nat.mul_succ];omega
  simp only [Nat.add_mul]
  omega

variable {p : ℕ}
attribute [local irreducible] blast dispatch offer knownCode needed loaded

theorem long_order (busy : 0 < B.count (.inl J))
    (base : Base h L P) (kit : Navigation.Built h D₀)
    (kn : Shelf.Knows h ask w₀ c₀) (paid : Produces fee)
    (short : ∀ z, ((knownCode W).run z).2 ≤ p) :
    let u := stage h L P w₀ D₀
    Returned B (latest B J) u (dispatch ask (u,lodge J busy))
      (p+c₀*(10*Time.width n+1)+fee n+4) := by
  let st := stage h L P w₀ D₀
  let z := (st,lodge J busy)
  have eq := call_eq (w₀ := w₀) (P := P) (D₀ := D₀) busy base.lib
  obtain ⟨X,back,len,recX,pick⟩ := from_archive busy kn
  rw [← eq] at back pick
  obtain ⟨ret,read,time⟩ := paid base kit.jumps kit.days (h.peak J).1 B.lit
    (B.busy_used busy) (B.head_visible busy) recX
  have send := send_eq (w₀ := w₀) (P := P) busy base.lib kit X
  rw [← send] at ret read time
  obtain ⟨result,cost⟩ := dispatch_big (z := z) (get := ask) (A := X) rfl back ret
  change Returned _ _ st (dispatch ask z) _
  rw [Returned,result,cost]
  refine ⟨rfl,?_,joined_cost (short z) pick base.size.depth time ?_⟩
  · rw [len] at read
    exact from_shell read
  have length := read.length
  rw [Array.length_toList] at length
  exact le_trans (by exact Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) length.symm.le

theorem short_order {v : Job} (base : Stage W) (off : v.1 ≠ 3)
    (showing : Delivery B e₁ (if v.1 = 2 then root v.2.1
      else if v.1 = 1 then loose v.2.1 else #[]).toList)
    (paid : ∀ z, (short z).2 ≤ p) :
    Returned B e₁ base (dispatch ask (base,v)) (p+2) := by
  obtain ⟨val,time⟩ := dispatch_small ask (z := (base,v)) off
  rw [Returned,val,time,short_spec]
  refine ⟨rfl,showing,?_⟩
  rw [Nat.mul_succ]
  have := paid v
  dsimp only
  omega

end GMP.Panels.Thick.Census

namespace GMP.Panels.Thick.Census

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Offering GMP.Panels.FrozenChart.Scene.Day GMP.Queries.Tracks
variable {A : Axis.Tape} {r₀ s₀ : ℕ} {u₀ v₀ : h.Tile} {q₀ : Delta.Room W}
variable {J₀ : h.Peak} {busy : 0 < B.count (.inl J)}
  {D₀ : Navigation.Atlas} {p₁ : Fin m} {e₁ : Stamp h} {U : Commit.Ledger}
  {X : Array ℕ} {fee cost : ℕ → ℕ}
open GMP.Near.Micro



def Fulfilled (ask : Shelf.Get W) (c : ℕ) (fee : ℕ → ℕ) :=
  ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive} {h : FrozenChart G s t k a}
      {L : Library} {P : Tour.Points} {B : h.Bag} {w : W} {D : Navigation.Atlas}
      {e : Stamp h},
    Base h L P → Navigation.Built h D → Shelf.Knows h ask w c → valid B e →
    let u := stage h L P w D
    Returned B e u (dispatch ask (u,job B e)) (fee n)

theorem Returned.mono {d : Stage W} {r : Run (Stage W × Offering.Roll)}
    (v : Returned B e₁ d r i) (l : i ≤ j) : Returned B e₁ d r j :=
  ⟨v.1,v.2.1,v.2.2.trans (Nat.mul_le_mul_right _ l)⟩

attribute [local irreducible] dispatch stage knownCode

theorem orders (ask : Shelf.Get W) (c : ℕ) :
    ∃ fee, Poly Time.width fee ∧ Fulfilled ask c fee := by
  obtain ⟨fee,p,a⟩ := products
  obtain ⟨d,last⟩ := short_time
  obtain ⟨e,init⟩ := (knownCode W).bounded
  have u := (Poly.const Time.width c).mul (((Poly.const _ 10).mul (.param _)).plus 1)
  have z := (((Poly.const _ e).add u).add p).plus 4
  refine ⟨_,z.plus (d+2),?_⟩
  intro n m k G s t a₀ h L P B w D g base kit kn ok
  let t₀ := stage h L P w D
  change Returned B g t₀ (dispatch ask (t₀,job B g))
    (e+c*(10*Time.width n+1)+fee n+4+(d+2))
  have small (u : Job) (off : u.1 ≠ 3) {g : Stamp h}
      (delivery : Delivery B g (if u.1 = 2 then root u.2.1 else
        if u.1 = 1 then loose u.2.1 else #[]).toList) :
      Returned B g t₀ (dispatch ask (t₀,u))
        (e+c*(10*Time.width n+1)+fee n+4+(d+2)) :=
    (short_order t₀ off delivery last).mono (Nat.le_add_left _ _)
  rcases g with v|⟨J|p,i⟩
  · exact small _ (by simp [job]) (from_root _ _)
  · by_cases eq : i = B.count (.inl J)
    · subst i
      have busy := ok.1
      rw [job,ite_eq_left rfl,dite_eq_left busy]
      exact (long_order busy base kit kn a init).mono (Nat.le_add_right _ _)
    rw [job,ite_eq_right eq]
    exact small _ (by decide) (skipped eq)
  exact small _ (by simp [job]) (from_loose ok)

end GMP.Panels.Thick.Census
