import GMP.Panels.RetrySpec

/-!
# Integrating auxiliary searches with the paid capped sweep

A repair is never a success of the enclosing trial. Only a complete
main route can invoke the commitment and output routines.
-/

namespace GMP.Panels.Short

open GMP.Cost Colors Dispatch Stack

variable {S X : Type} {n : ℕ} (D : Backend S) (H : Tools S) (I : Inspect S)

def trial (p : Payload S × Keys) : Run (Payload S × Bool) :=
  Cost.bind (frame (Short.ask D.service.directory H I) ((p.2.1,p.1.2),p.1.1,p.2)) fun z =>
  branch (ret z.2.2)
    (fun _ =>
      let t := winner D (z.1,z.2.1)
      ((t.1,true),t.2))
    (fun _ => ret ((z.2.1,z.1.2),false))

theorem trial_checked : Checked Bit (trial D H I) := by
  certify_cost [Checked.frame (W := ℕ × Output) (Short.ask_checked D.service.directory H I),
    winner_checked D]

def routine : Trial S := ⟨trial D H I,trial_checked D H I⟩

theorem trial_no (w : Work S) (o : Output) (k : Keys)
    (miss : (Short.ask D.service.directory H I (w,k)).1.2 = false) :
    let z := Short.ask D.service.directory H I (w,k)
    (routine D H I).run ((w,o),k) = (((z.1.1,o),false),z.2+2) := by
  simp only [routine,trial,Cost.bind,branch,frame,miss,ret,Bool.false_eq_true,ite_false]

theorem trial_yes (w : Work S) (o : Output) (k : Keys)
    (hit : (Short.ask D.service.directory H I (w,k)).1.2 = true) :
    let z := Short.ask D.service.directory H I (w,k)
    let t := winner D ((k.1,o),z.1.1)
    (routine D H I).run ((w,o),k) = ((t.1,true),z.2+t.2+2) := by
  simp only [routine,trial,Cost.bind,branch,frame,hit,ret,ite_true,Prod.mk.injEq,true_and]
  omega

variable {D H I} (G : Arena D X n)

structure Law (H : Tools S) (I : Inspect S) : Prop where
  access : ∀ x, G.good x → ∃ L : Guide (G.board x),
    ∃ P : Protocol L (G.catalog x) H I, (P.unit+13)*(G.height+1) ≤ (G.catalog x).price
  rate_le : ∀ x, G.good x → rate (G.catalog x) ≤ G.tariff
  root : ∀ x, G.good x → ∀ i j, G.central i j →
    (G.board x).level i = G.height ∧ (G.board x).Reach i j
  persists : ∀ x p y, G.change x p y → ∀ i j, (G.board y).Possible i j →
    (G.board x).Possible i j
  commit : ∀ x u w, G.Present x u w → 0 < G.fuel x → ∀ i j, G.central i j →
    ∀ xs, (G.board x).Route i j xs → Stored w.2 ((i,j)::xs) → G.Advanced x u w i j

variable {G} {x : X} {u : Front (Fin n)} {w : Work S} {i j : Fin n}

theorem Law.test (law : Law G H I) (ready : G.Present x u w) (free : 0 < G.fuel x) (m : Mask)
    (root : G.central i j) :
    G.Tested x u w m i j
      ((routine D H I).run ((w,G.labels,m),G.height,i.val,j.val)) := by
  obtain ⟨ht,reach⟩ := law.root _ ready.good _ _ root
  have space : (G.board x).level i < w.2.size := ht ▸ ready.space
  obtain ⟨L,P,bound⟩ := law.access _ ready.good
  have result := P.ask_spec ready.fit ready.accurate reach space (by rwa [ht])
  rw [ht] at result
  obtain ⟨v,fit,valid,len,out,paid⟩ := result
  let z := Short.ask D.service.directory H I (w,G.height,i.val,j.val)
  have current : G.Present x v z.1.1 :=
    ⟨ready.good,fit,valid,len.symm ▸ ready.space⟩
  have tariff := law.rate_le x ready.good
  change Reports (G.board x) i j z.1.1.2 z.1.2 at out
  change z.2 + G.account x v z.1.1 ≤ G.account x u w + (rate (G.catalog x)+22) at paid
  cases signal : z.1.2 with
  | false =>
    rw [trial_no D H I _ _ _ signal]
    rw [signal] at out
    refine ⟨x,v,current,rfl,.no out,?_⟩
    change z.2+2+G.account x v z.1.1 ≤ G.account x u w + _ + 0
    omega
  | true =>
    rw [signal] at out
    change ∃ path, (G.board x).Route i j path ∧ Stored z.1.1.2 ((i,j)::path) at out
    obtain ⟨path,existsPath,stored⟩ := out
    obtain ⟨y,v',p,next,step,len,record,miss,spent⟩ :=
      law.commit _ _ _ current free _ _ root _ existsPath stored
    rw [trial_yes D H I _ _ _ signal,winner_eq D _ _ _ record len]
    refine ⟨y,v',next,rfl,.yes step miss,?_⟩
    let t := D.commit.run (z.1.1,G.height)
    change t.2 + G.account y v' t.1 ≤ G.account x v z.1.1 + G.fee at spent
    change z.2 + (t.2+4+23*(G.height+1)) + 2 + G.account y v' t.1 ≤
      G.account x u w + _ + G.success
    unfold Arena.success
    omega

theorem Law.runs (law : Law G H I) : G.Runs (routine D H I) :=
  ⟨law.persists,fun _ _ _ g free m _ _ root => law.test g free m root⟩

end GMP.Panels.Short
