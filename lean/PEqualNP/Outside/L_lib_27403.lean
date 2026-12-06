import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27403.Chk

noncomputable section

def neg (l : Nat) : Nat :=
  match Nat.beq (Nat.mod l (nat_lit 2)) (nat_lit 0) with
  | true => Nat.add l (nat_lit 1)
  | false => Nat.sub l (nat_lit 1)

def bit (T l : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight T l) (nat_lit 1)) (nat_lit 1)

def setBit (T u : Nat) : Nat := Nat.lor T (Nat.shiftLeft (nat_lit 1) u)

theorem bit_eq_testBit (T l : Nat) : bit T l = T.testBit l := by
  have h : Nat.land (Nat.shiftRight T l) 1 = (T >>> l) % 2 := Nat.and_one_is_mod _
  unfold bit
  rw [h, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff,
    decide_eq_true_eq]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

theorem bit_setBit (T u l : Nat) : bit (setBit T u) l = (bit T l || decide (u = l)) := by
  have h : setBit T u = T ||| (1 <<< u) := rfl
  rw [h, bit_eq_testBit, bit_eq_testBit, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

def litVal (a : Nat → Bool) (l : Nat) : Bool := a (l / 2) == (l % 2 == 0)

def ClauseSat (a : Nat → Bool) (c : List Nat) : Prop := ∃ l ∈ c, litVal a l = true

def FormulaSat (F : List (List Nat)) : Prop := ∃ a : Nat → Bool, ∀ c ∈ F, ClauseSat a c

theorem litVal_neg (a : Nat → Bool) (l : Nat) : litVal a (neg l) = !litVal a l := by
  have hn : neg l = if l % 2 = 0 then l + 1 else l - 1 := by
    unfold neg
    cases hb : Nat.beq (Nat.mod l 2) 0 with
    | false =>
      have h1 : ¬ (l % 2 = 0) := Nat.ne_of_beq_eq_false hb
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]; rfl
    | true =>
      have h1 : l % 2 = 0 := Nat.eq_of_beq_eq_true hb
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
  rw [hn]
  unfold litVal
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) / 2 = l / 2 := by omega
    have h2 : (l + 1) % 2 = 1 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), h1, h2, h]
    cases a (l / 2) <;> rfl
  · have h1 : (l - 1) / 2 = l / 2 := by omega
    have h2 : (l - 1) % 2 = 0 := by omega
    have h3 : l % 2 = 1 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), h1, h2, h3]
    cases a (l / 2) <;> rfl

inductive Trie where
  | nil : Trie
  | node (v : Option Nat) (l r : Trie) : Trie

namespace Trie

def get (t : Trie) : Nat → Option Nat :=
  Trie.rec (motive := fun _ => Nat → Option Nat) (fun _ => none)
    (fun v _ _ ihl ihr k =>
      Bool.rec
        (Bool.rec (ihr (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1))) (ihl (Nat.div k (nat_lit 2)))
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        v (Nat.beq k (nat_lit 0))) t

def root (t : Trie) : Option Nat := Trie.rec (motive := fun _ => Option Nat) none (fun v _ _ _ _ => v) t
def left (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ l _ _ _ => l) t
def right (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ _ r _ _ => r) t

def set (fuel : Nat) : Trie → Nat → Option Nat → Trie :=
  Nat.rec (motive := fun _ => Trie → Nat → Option Nat → Trie) (fun t _ _ => t)
    (fun _ ih t k o =>
      Bool.rec
        (Bool.rec (.node t.root t.left (ih t.right (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1)) o))
          (.node t.root (ih t.left (Nat.div k (nat_lit 2)) o) t.right)
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        (.node o t.left t.right) (Nat.beq k (nat_lit 0))) fuel

def All (P : Nat → Prop) : Trie → Prop
  | .nil => True
  | .node v l r => (∀ c, v = some c → P c) ∧ All P l ∧ All P r

theorem All.get {P : Nat → Prop} :
    ∀ {t : Trie} {k : Nat} {c : Nat}, All P t → t.get k = some c → P c
  | .nil, _, _, _, h => by simp [Trie.get] at h
  | .node v l r, k, c, ⟨hv, hl, hr⟩, h => by
    change Bool.rec (Bool.rec (r.get _) (l.get _) _) v _ = some c at h
    cases h0 : Nat.beq k 0
    · rw [h0] at h
      cases h1 : Nat.beq (Nat.mod k 2) 1
      · rw [h1] at h; exact All.get hr h
      · rw [h1] at h; exact All.get hl h
    · rw [h0] at h; exact hv c h

theorem All.root {P : Nat → Prop} {t : Trie} (h : All P t) :
    ∀ c, t.root = some c → P c := by
  cases t with
  | nil => intro c hc; cases hc
  | node v l r => exact h.1

theorem All.left {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.left := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.1

theorem All.right {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.right := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.2

theorem All.set {P : Nat → Prop} :
    ∀ (fuel : Nat) {t : Trie} (k : Nat) {o : Option Nat},
      All P t → (∀ c, o = some c → P c) → All P (Trie.set fuel t k o)
  | 0, _, _, _, ht, _ => ht
  | fuel + 1, t, k, o, ht, ho => by
    change All P (Bool.rec (Bool.rec (.node t.root t.left (Trie.set fuel t.right _ o))
      (.node t.root (Trie.set fuel t.left _ o) t.right) _) (.node o t.left t.right) _)
    cases h0 : Nat.beq k 0
    · cases h1 : Nat.beq (Nat.mod k 2) 1
      · exact ⟨ht.root, ht.left, All.set fuel _ ht.right ho⟩
      · exact ⟨ht.root, All.set fuel _ ht.left ho, ht.right⟩
    · exact ⟨ho, ht.left, ht.right⟩

end Trie

theorem bit_land (x y l : Nat) : bit (Nat.land x y) l = (bit x l && bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_and x y l

theorem bit_xor (x y l : Nat) : bit (Nat.xor x y) l = (bit x l ^^ bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_xor x y l

theorem bit_zero (l : Nat) : bit 0 l = false := by
  rw [bit_eq_testBit]; exact Nat.zero_testBit l

theorem bit_pow (u l : Nat) : bit (Nat.shiftLeft 1 u) l = decide (u = l) := by
  have h : Nat.shiftLeft 1 u = 1 <<< u := rfl
  rw [bit_eq_testBit, h, Nat.one_shiftLeft, Nat.testBit_two_pow]

def mask : List Nat → Nat
  | [] => 0
  | l :: ls => setBit (mask ls) l

theorem bit_mask : ∀ (c : List Nat) (l : Nat), bit (mask c) l = true ↔ l ∈ c
  | [], l => by simp [mask, bit_zero]
  | x :: xs, l => by
    rw [mask, bit_setBit, Bool.or_eq_true, bit_mask xs l, decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.elim Or.inr (fun h => Or.inl h.symm),
      fun h => h.elim (fun h => Or.inr h.symm) Or.inl⟩

abbrev Cont := Trie → Nat → Bool → Nat → Nat → Nat → Bool

def stepRead (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec
    (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x (nat_lit 0)))
    (k db (Nat.succ x) false C F P)
    (Nat.beq id (nat_lit 0))

def stepUnit (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec false (k db id true C (setBit F (neg x)) 0) (Nat.beq P (Nat.shiftLeft (nat_lit 1) x))

def stepClause (k : Cont) (db : Trie) (id C F D : Nat) : Bool :=
  Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
    (Bool.rec (k (db.set 64 (Nat.sub id (nat_lit 1)) (some C)) 0 false 0 0 0) true
      (Nat.beq C (nat_lit 0)))
    (Nat.beq (Nat.xor D (Nat.land D F)) (nat_lit 0))

def stepHint (k : Cont) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (stepClause k db id C F) (db.get x)

def tokenStep (k : Cont) (x : Nat) : Cont := fun db id mode C F P =>
  Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P (nat_lit 0)))
    mode

def stop : Cont := fun _ _ _ _ _ _ => false

def runS (e : Cont) (toks : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e (fun x _ k => tokenStep k x) toks

def runWord (W M fuel w : Nat) (k : Cont) : Cont :=
  Nat.rec (motive := fun _ => Nat → Cont) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w

def fuelW : Nat := 1024

def runW (e : Cont) (W : Nat) (words : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e
    (fun w _ k => runWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words

def entryIn (db : Trie) (e : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun q lits _ =>
      Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q (nat_lit 1)))) e

def verify (B : List (List Nat)) : Cont := fun db _ _ _ _ _ =>
  List.rec (motive := fun _ => Bool) true (fun e _ ih => Bool.rec false ih (entryIn db e)) B

def loadF : List (List Nat) → List Nat → Trie → Trie
  | [], _, t => t
  | _ :: _, [], t => t
  | c :: cs, q :: qs, t =>
    loadF cs qs (Bool.rec (t.set 64 (Nat.sub q 1) (some (mask c))) t (Nat.beq q 0))

def loadB : List (List Nat) → Trie → Trie
  | [], t => t
  | [] :: es, t => loadB es t
  | (q :: lits) :: es, t => loadB es (t.set 64 (Nat.sub q 1) (some (mask lits)))

def check (F : List (List Nat)) (fk : List Nat) (toks : List Nat) : Bool :=
  runS stop toks (loadF F fk .nil) 0 false 0 0 0

def checkW (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadF F fk .nil) 0 false 0 0 0

def checkFirst (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) : Bool :=
  runW (verify B) W words (loadF F fk .nil) 0 false 0 0 0

def checkSeg (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat)) : Bool :=
  runW (verify B') W words (loadB B .nil) 0 false 0 0 0

def checkLast (B : List (List Nat)) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadB B .nil) 0 false 0 0 0

section Soundness

variable (a : Nat → Bool)

def MaskSat (m : Nat) : Prop := ∃ l, bit m l = true ∧ litVal a l = true

def BitsFalse (F : Nat) : Prop := ∀ l, bit F l = true → litVal a l = false

def EntriesSat (B : List (List Nat)) : Prop := ∀ e ∈ B, ClauseSat a e.tail

def HintInv (C F P : Nat) : Prop :=
  (∀ x, bit C x = true → litVal a x = false) →
    BitsFalse a F ∧ (P = 0 ∨ ∃ w, bit P w = true ∧ litVal a w = true)

theorem witness_U {F D : Nat} (hF : BitsFalse a F) (hD : MaskSat a D) :
    ∃ w, bit (Nat.xor D (Nat.land D F)) w = true ∧ litVal a w = true := by
  obtain ⟨w, hwD, hwv⟩ := hD
  have hwF : bit F w = false := by
    cases hb : bit F w
    · rfl
    · rw [hF w hb] at hwv; exact absurd hwv (by simp)
  exact ⟨w, by rw [bit_xor, bit_land, hwD, hwF]; rfl, hwv⟩

def Good (Q : Prop) (k : Cont) : Prop :=
  ∀ db id mode C F P, db.All (MaskSat a) → (mode = true → HintInv a C F P) →
    k db id mode C F P = true → Q

theorem stop_good (Q : Prop) : Good a Q stop := by
  intro _ _ _ _ _ _ _ _ h
  exact absurd h (by simp [stop])

theorem tokenStep_good {Q : Prop} {k : Cont} (hk : Good a Q k) (x : Nat) :
    Good a Q (tokenStep k x) := by
  intro db id mode C F P hdb hinv h
  change Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P 0)) mode = true at h
  cases mode with
  | false =>
    change Bool.rec
      (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x 0))
      (k db (Nat.succ x) false C F P) (Nat.beq id 0) = true at h
    cases hi : Nat.beq id 0
    · rw [hi] at h
      cases hx : Nat.beq x 0
      · rw [hx] at h
        exact hk db id false _ F P hdb (by simp) h
      · rw [hx] at h
        exact hk db id true C C 0 hdb (fun _ hC => ⟨hC, Or.inl rfl⟩) h
    · rw [hi] at h
      exact hk db _ false C F P hdb (by simp) h
  | true =>
    have hinv := hinv rfl
    cases hP : Nat.beq P 0
    ·
      rw [hP] at h
      change Bool.rec false (k db id true C (setBit F (neg x)) 0)
        (Nat.beq P (Nat.shiftLeft 1 x)) = true at h
      cases hu : Nat.beq P (Nat.shiftLeft 1 x)
      · rw [hu] at h; exact absurd h (by simp)
      · rw [hu] at h
        refine hk db id true C _ 0 hdb (fun _ hC => ⟨?_, Or.inl rfl⟩) h
        obtain ⟨hF, hPw⟩ := hinv hC
        rcases hPw with hP0 | ⟨w, hw, hwv⟩
        · rw [hP0] at hP; exact absurd hP (by simp)
        · rw [Nat.eq_of_beq_eq_true hu, bit_pow, decide_eq_true_eq] at hw
          subst hw
          intro l hl
          rw [bit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hl
          rcases hl with hl | rfl
          · exact hF l hl
          · rw [litVal_neg, hwv]; rfl
    ·
      rw [hP] at h
      change Option.rec false (stepClause k db id C F) (db.get x) = true at h
      cases hg : db.get x with
      | none => rw [hg] at h; exact absurd h (by simp)
      | some D =>
        rw [hg] at h
        have hD : MaskSat a D := Trie.All.get hdb hg
        change Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
          (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0 0) true
            (Nat.beq C 0))
          (Nat.beq (Nat.xor D (Nat.land D F)) 0) = true at h
        cases hU : Nat.beq (Nat.xor D (Nat.land D F)) 0
        · rw [hU] at h
          refine hk db id true C F _ hdb (fun _ hC => ⟨(hinv hC).1, Or.inr ?_⟩) h
          exact witness_U a (hinv hC).1 hD
        · rw [hU] at h

          have hCsat : MaskSat a C := by
            apply Classical.byContradiction
            intro hn
            have hC : ∀ y, bit C y = true → litVal a y = false := by
              intro y hy
              cases hv : litVal a y
              · rfl
              · exact absurd ⟨y, hy, hv⟩ hn
            obtain ⟨w, hw, _⟩ := witness_U a (hinv hC).1 hD
            rw [Nat.eq_of_beq_eq_true hU, bit_zero] at hw
            exact absurd hw (by simp)
          cases hC0 : Nat.beq C 0
          · rw [hC0] at h
            exact hk _ _ false 0 0 0
              (Trie.All.set 64 _ hdb (fun c hc => by cases hc; exact hCsat)) (by simp) h
          · obtain ⟨w, hw, _⟩ := hCsat
            rw [Nat.eq_of_beq_eq_true hC0, bit_zero] at hw
            exact absurd hw (by simp)

theorem runS_good {Q : Prop} {e : Cont} (he : Good a Q e) :
    ∀ toks : List Nat, Good a Q (runS e toks)
  | [] => he
  | x :: xs => tokenStep_good a (runS_good he xs) x

theorem runWord_good {Q : Prop} (W M : Nat) {k : Cont} (hk : Good a Q k) :
    ∀ fuel w, Good a Q (runWord W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good a Q (Bool.rec (tokenStep (runWord W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep_good a (runWord_good W M hk fuel _) _
    · exact hk

theorem runW_good {Q : Prop} {e : Cont} (he : Good a Q e) (W : Nat) :
    ∀ words : List Nat, Good a Q (runW e W words)
  | [] => he
  | w :: ws => by
    have h := runWord_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runW_good he W ws) fuelW w
    exact h

theorem clauseSat_of_maskSat {c : List Nat} (h : MaskSat a (mask c)) : ClauseSat a c := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mp hl, hv⟩

theorem maskSat_of_clauseSat {c : List Nat} (h : ClauseSat a c) : MaskSat a (mask c) := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mpr hl, hv⟩

theorem verify_good (B : List (List Nat)) : Good a (EntriesSat a B) (verify B) := by
  intro db _ _ _ _ _ hdb _ h
  induction B with
  | nil => intro e he; simp at he
  | cons e es ih =>
    change Bool.rec false (List.rec (motive := fun _ => Bool) true
      (fun e _ ih => Bool.rec false ih (entryIn db e)) es) (entryIn db e) = true at h
    cases he : entryIn db e
    · rw [he] at h; exact absurd h (by simp)
    · rw [he] at h
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · cases e' with
        | nil => simp [entryIn] at he
        | cons q lits =>
          change Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q 1)) = true
            at he
          cases hg : db.get (Nat.sub q 1) with
          | none => rw [hg] at he; exact absurd he (by simp)
          | some D =>
            rw [hg] at he
            have hD := Trie.All.get hdb hg
            rw [Nat.eq_of_beq_eq_true he] at hD
            exact clauseSat_of_maskSat a hD
      · exact ih h e' he'

theorem loadF_all : ∀ (F : List (List Nat)) (fk : List Nat) {t : Trie}, t.All (MaskSat a) →
    (∀ c ∈ F, ClauseSat a c) → (loadF F fk t).All (MaskSat a)
  | [], _, _, ht, _ => ht
  | _ :: _, [], _, ht, _ => ht
  | c :: cs, q :: qs, t, ht, hF => by
    unfold loadF
    apply loadF_all cs qs _ (fun c' hc' => hF c' (List.mem_cons_of_mem _ hc'))
    cases Nat.beq q 0
    · exact Trie.All.set 64 _ ht (fun c' hc' => by
        cases hc'; exact maskSat_of_clauseSat a (hF c List.mem_cons_self))
    · exact ht

theorem loadB_all : ∀ (B : List (List Nat)) {t : Trie}, t.All (MaskSat a) →
    EntriesSat a B → (loadB B t).All (MaskSat a)
  | [], _, ht, _ => ht
  | [] :: es, _, ht, hB => loadB_all es ht (fun e he => hB e (List.mem_cons_of_mem _ he))
  | (q :: lits) :: es, t, ht, hB => by
    unfold loadB
    apply loadB_all es _ (fun e he => hB e (List.mem_cons_of_mem _ he))
    exact Trie.All.set 64 _ ht (fun c' hc' => by
      cases hc'; exact maskSat_of_clauseSat a (hB _ List.mem_cons_self))

end Soundness

theorem check_sound (F : List (List Nat)) (fk toks : List Nat) (h : check F fk toks = true) :
    ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runS_good a (stop_good a False) toks _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkW_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (h : checkW F fk W words = true) : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runW_good a (stop_good a False) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkFirst_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) (h : checkFirst F fk W words B = true) :
    ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a B := fun a ha =>
  runW_good a (verify_good a B) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkSeg_sound (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat))
    (h : checkSeg B W words B' = true) : ∀ a, EntriesSat a B → EntriesSat a B' := fun a hB =>
  runW_good a (verify_good a B') W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

theorem checkLast_sound (B : List (List Nat)) (W : Nat) (words : List Nat)
    (h : checkLast B W words = true) : ∀ a, EntriesSat a B → False := fun a hB =>
  runW_good a (stop_good a False) W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

def unpackWord (W M fuel w : Nat) (rest : List Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => rest)
    (fun _ ih w => Bool.rec (Nat.land w M :: ih (Nat.shiftRight w W)) rest (Nat.beq w (nat_lit 1)))
    fuel w

def unpack (W : Nat) (words : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun w _ ih => unpackWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) 1024 w ih)
    words

def decodeF (toks : List Nat) : List (List Nat) :=
  List.rec (motive := fun _ => List (List Nat)) []
    (fun x _ acc =>
      Bool.rec (List.rec (motive := fun _ => List (List Nat)) [[x]] (fun c cs _ => (x :: c) :: cs) acc)
        ([] :: acc) (Nat.beq x (nat_lit 0)))
    toks

end

end PEqualNP.Outside.L_lib_27403.Chk

namespace PEqualNP.Outside.L_lib_27403
open PEqualNP.Outside.L_lib_27403.Chk

def cnfC (k n : ℕ) (E : List (ℕ × ℕ)) : List (List ℕ) :=
  (List.range n).map (fun v => (List.range k).map (fun c => 2 * (k * v + c + 1))) ++
  E.flatMap (fun e => (List.range k).map (fun c => [2 * (k * e.1 + c + 1) + 1, 2 * (k * e.2 + c + 1) + 1]))

open Classical in
theorem col_sat (k n : ℕ) (hk : 0 < k) (E : List (ℕ × ℕ)) (col : ℕ → Fin k)
    (h : ∀ e ∈ E, col e.1 ≠ col e.2) : FormulaSat (cnfC k n E) := by
  let a : ℕ → Bool := fun x => decide (1 ≤ x ∧ ((col ((x - 1) / k)) : ℕ) = (x - 1) % k)
  have av : ∀ v c, c < k → (a (k * v + c + 1) = true ↔ ((col v) : ℕ) = c) := by
    intro v c hc
    have h1 : (k * v + c + 1 - 1) / k = v := by
      rw [show k * v + c + 1 - 1 = c + k * v by omega, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hc]; simp
    have h2 : (k * v + c + 1 - 1) % k = c := by
      rw [show k * v + c + 1 - 1 = c + k * v by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    simp only [a, h1, h2, decide_eq_true_eq]; omega
  have lp : ∀ x, litVal a (2 * x) = a x := by
    intro x; unfold litVal; rw [show 2 * x / 2 = x by omega, show 2 * x % 2 = 0 by omega]; simp
  have ln : ∀ x, litVal a (2 * x + 1) = !a x := by
    intro x; unfold litVal; rw [show (2 * x + 1) / 2 = x by omega, show (2 * x + 1) % 2 = 1 by omega]
    cases a x <;> rfl
  refine ⟨a, ?_⟩
  intro cl hcl
  simp only [cnfC, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hcl
  rcases hcl with ⟨v, _, rfl⟩ | ⟨e, he, c, hc, rfl⟩
  · refine ⟨2 * (k * v + (col v : ℕ) + 1), List.mem_map.2 ⟨_, List.mem_range.2 (col v).isLt, rfl⟩, ?_⟩
    rw [lp, av _ _ (col v).isLt]
  · by_cases h1 : ((col e.1) : ℕ) = c
    · have h2 : ((col e.2) : ℕ) ≠ c := fun h2 => h e he (Fin.ext (h1.trans h2.symm))
      have hf : a (k * e.2 + c + 1) = false := by
        cases hh : a (k * e.2 + c + 1)
        · rfl
        · exact absurd ((av _ _ hc).1 hh) h2
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
      rw [ln, hf]; rfl
    · have hf : a (k * e.1 + c + 1) = false := by
        cases hh : a (k * e.1 + c + 1)
        · rfl
        · exact absurd ((av _ _ hc).1 hh) h1
      refine ⟨_, List.mem_cons_self .., ?_⟩
      rw [ln, hf]; rfl

def E0 : List (ℕ × ℕ) := [(0, 4), (0, 6), (0, 15), (1, 5), (1, 12), (1, 15), (1, 18), (1, 22), (2, 7), (2, 17), (2, 19), (2, 27), (3, 4), (3, 13), (3, 24), (3, 29), (4, 8), (4, 17), (5, 11), (5, 30), (6, 7), (6, 17), (6, 25), (7, 10), (7, 26), (8, 15), (8, 29), (9, 15), (9, 20), (9, 22), (10, 14), (10, 19), (10, 33), (11, 12), (11, 16), (11, 27), (12, 16), (12, 18), (13, 17), (13, 22), (13, 27), (14, 20), (14, 26), (14, 32), (15, 21), (15, 23), (15, 25), (15, 28), (15, 31), (16, 30), (18, 30), (19, 21), (19, 31), (20, 24), (20, 28), (21, 27), (22, 24), (23, 29), (23, 33), (24, 32), (25, 26), (26, 28), (29, 32), (31, 33), (32, 33)]

def fk : List ℕ := [1,  2,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13,  14,  15,  16,  17,  18,  19,  20,  21,  22,  23,  24,  25,  26,  27,  28,  29,  30,  31,  32,  33,  34,  35,  36,  37,  38,  39,  40,  41,  42,  43,  44,  45,  46,  47,  48,  49,  50,  51,  52,  53,  54,  55,  56,  57,  58,  59,  60,  61,  62,  63,  64,  65,  66,  67,  68,  69,  70,  71,  72,  73,  74,  75,  76,  77,  78,  79,  80,  81,  82,  83,  84,  85,  86,  87,  88,  89,  90,  91,  92,  93,  94,  95,  96,  97,  98,  99,  100,  101,  102,  103,  104,  105,  106,  107,  108,  109,  110,  111,  112,  113,  114,  115,  116,  117,  118,  119,  120,  121,  122,  123,  124,  125,  126,  127,  128,  129,  130,  131,  132,  133,  134,  135,  136,  137,  138,  139,  140,  141,  142,  143,  144,  145,  146,  147,  148,  149,  150,  151,  152,  153,  154,  155,  156,  157,  158,  159,  160,  161,  162,  163,  164,  165,  166,  167,  168,  169,  170,  171,  172,  173,  174,  175,  176,  177,  178,  179,  180,  181,  182,  183,  184,  185,  186,  187,  188,  189,  190,  191,  192,  193,  194,  195,  196,  197,  198,  199,  200,  201,  202,  203,  204,  205,  206,  207,  208,  209,  210,  211,  212,  213,  214,  215,  216,  217,  218,  219,  220,  221,  222,  223,  224,  225,  226,  227,  228,  229]

def words : List ℕ := [
  0x13a83466600797d4e4545a09cca40daa53854069452810781a0226d2b87808252e9cd74a3360144c6b3126cca28030acc0005da9924742e158a43116098381a7c8081e4308b99481b54be106a72f03cc2f42b9f0ea7f33adc263c519b000bb53269245c1f8c42cf40d27db2a1762a8387d752bd8c3d3c1f9ea871b821f0897b15538494695cf83b3a2b5600054a8924662f8fc2cf847129e46208195124605915ee4f18030020b1900110662f950903f043e11e640813018634412d0a00331388af7018649c1524a58305006a5596534c00124892a059ec143d9d8faea1c0247a7b45058009244218fc3a7a82c8a8b24a1d481b27031529c26a488e592a034e01211014a249378d0962e108ac280304004324e29a6016384b06110ea4ab08f8ec500693ed64c0655eb14eab87a75068cc4a5d39ae800bb532893492309582cf4089b4c6691e8a80c0e010a4be111d800d42f13049e6194cb593a664f068540613985426b1497cd0111701cda3f188f024020790d481b51b1022e653a6cd6953f9e1528d2903478092402ca2971c9e48e8643058980c458e49e30060055ab04dab506a71d9d016321699cae7c3a9fc00882f95094441f821e41a4fb59426b4c0645c074e9986260153c146c408b984e2554a3404002402cda57038908e860f010980c0d9489e3019020180156ac136ad41a9c6a6e058c80a292f03cc2e93fb0d2c184a9343a470b00c6e720c9442ae8002d524742e158944416021e23c090086007078f45e5f34044500635b94006c160a84c1a08011e0143db10fa9e55070b00e57b6cb6a2002b1467e2b310329b32a65ac2877a78341b2aa8cd868088c00e6b1f0bc76100103c86a40d84ddca94e1b52ca7461501a46059452ea1761250e860b1f5d44e06224704d1782802af58a755c85540f4ea0d1981c54532522d98960c2549a00491d0c256251105817043a4349f6b28cd8980c8c00e9b328bcbe287784ddca1761f5d4a74611816494393818891c1345e0a00a755c85540f4ea0d1981c54600797dd2af74144921b2300124742e15894441605410e8318a80c6c0889dd66b4a9481a554e2a036a5219a47a0e01045da005314058280d0480cef0aa058e835e290367609aa48a79210014c843a04ddc06159804eeb1801cd63e178ec002c14068220676850f6c43fa7d541c2d0395ada2ca8400ae509f0acec0207cae1d119b02204001a4c20312800d4270d019d61645b310e794b06070094ab08767700249107d1e3a82c8965a1cf2940c0e01297618f4f07e0a1f53c580716d44a20d284d62e038c5ce11732a51a480591d0c4c0627db27b6222c724f182a8380c00ab56083538ece80b19014520057248e85f2b128882c0a821d21b53a6d4a43290341c022aa58263f36044d26113018d6e51599938194cb593c1a509ac525f1701c62e708b99528d2402c8e86260309e300600536ad41a9c1632028a4bc0f51b6cc2b10d918a249002bce85c251105815043a01a534d9552ca60d9b022a5219a47a0e011adca2b3004c781b231449200540c42a100239c2a8163a157aa40d9e026a7221dc820054208e811730000625038904c060f01052620e958006b1506808e5,
  0x1149781e6180a84d6292f844762e038c5f4735d19d6e252e8b4ce573e17552b1668017692468fdf4e50d918d4110a00cda960c92c00682a8a82c048321c9c0c2402c9a9223964e01211014de34258b8422b040041a3922a2d14165240d12cb439e528181c0252ec31e9e000ac4d248fe722b0e85e240b02809050ca74cc996b0a80c9e0d09c4aa362008007f6181c48960c079f6952680158a04d2491a561405c09046ca7834aa0e28db0af63270327e7aa64c8897b0980c55258ac4e180181800152300c441a818a4bea13580158a44d2490c561d0bc2c0481bd4fec644bd95c1c2aa5956d9360453c1a35b9546d81589d38190300132643498406251340d426b002b1489a49218ac3a178682c0481915501b093cd4e9b35a54a40d28c08aa994505912cb4a0612ec33f311441a4fb5930194e998da6315018525f509ac00ac5226924862b0bc4c1a0b40c081d2b07c906a0886006694a0549200361443416810103a560f920d4110c00cd2940a924a00d29a6d4d002aa65141643bfc36fe0b93528184bba4da63150184ef144bf50aa81b9bc1a33038a85a672b9f0ea7f12974e6ba1497d426b002ed6092309707e2f8092030030f0102a490e958a0ef353cc26ee1699cea7f1497c00a6420fc5e260d0580d007784ddca746118164943938184b48914b06e090800a711a9345e231602802514b8246e2d339d4fe0043a10e43f14090340c033fc06157405dd24b48914b06e090800a711a88c580a008246e860b22d981927094ba735d03466005da5d24883a184b856163a4349f6ca8d88aa0e2b58a7c0a1fd867b3b258303804a55963b3d0f4eaaf58801409244984acfd0a1fd867b3b258303804a55963b3d221e27d62ab038ab6ca7834a16ba6832af58a755c3d3a8dcde0d1981c54600797dfa9932099f4a3360b4ce573e1d4fe5d54ac59a005da491a3f18be9e24b48914b06e090800a711a88c580a008246e860b22d98b40ea5830b3282549a167f894ba735d00176b049220e85c2b0d8582706019e2e825a448a58370484005388d4462c0500412374305916992a034a2490a00ca6950c920d4eb0f01036fe12974e6ba0e88c08000189400bb5824910742e1586c2c1385818067f87566715a94468080c00c66520a91800b01b06c2cfe6ca7834aa0e285d8af631f5847e7aa1d2e940c225ec5006a5c9c552586006157394d3611222a5f0a67a05df61f1201800ad5826d5a3b3a01452573e17552675ba8cd80312899f4005da491a5f1f8c5fad94f069541c50bb15ec63f3d55ab01d9d0bc0f30bf0faea1e9ed141644bd82efb43a5ca00d2aa583e5736044d23d07008a69b089114cfa4d994d6620289850062b9f0baa958b34263c15981466c002ed248d1f8c44cfa0d27daca17626032af58a755c0051268f8612b3f01e5f371845434040180037390cca403112d03a1a022cca01d2397552b1668011a1e0b811f60f2f9b8c22a1a0200c001994806221b9c834f95a0756650299283a470b3d05a672b9f0ea7f028993665140185660002ed60a6491707e31133e90e4e06120164d4911cb270090880a6f1a12c5c2115820020b1c221d47c76280349f6b26032af58a755c3d,
  0x10389060070f3ecd6621797c0a261699cea7f299282c8a5dbe962cd2eaa40092468fc52e87aa25ec874b95610507920d4e3b3a1781e61850144c280309dd07f4f8acc0131e1681c3003a6dae59508bcd6a0450b4ce573e1d4fe005d2c1245c1f859141e5cae56eb538048c41039a4cce9027030ca8926a188c0b22a2d481b53b20925c378d0962e41421529c04004a8f6058e110ea3e23c7a75068ccea7f0289800ba491847e311485a144307009481b08b99528d243c88b0706004123753a6d0cf52903512f62ac2106a71d9d016323a9fc263c002e9247e2f9407e310b011e44307009481b08b99528d243c94e9b22c1ca40d06004a297048dd0cf544bd8ab0641a9c7674058c80a292f03cc2ae4e065326434984ea7f002e934923f1707e2a1385824e842910164a74124b4711a9345e0a008246e860b050068b4c86496540694d36474629a1251811b600294786dfc897ea155037378346607151801e7d6297d60ac450b4ce573e1d4fe005d2c140922e0fc2c8a7784ddc2d339d4fe0053210a03f140680d09759acac2603070082b3187cae00368a03406801b144fc1801d36651797c5a672b9f0007c308fc528f77049dea746118164542929d0492d1c46a4d1782802091ba182c8b4c9501a5181050066d2b864901e0214d2a1d2b1a9d626450a4be2e038c4d8a20d27db2aa0e06dfc897eabd6285540dcde0d1981c54600797d1e2d3395cf8753f80174b056281245c1f859141e5bae172b637048c81039a4cce9031a209c0c223a000ba491d0e05c2b130942c0a821d01e5bae172b637048c81039a4cce9027030c68825a14880b24968e235268bc1401048dd0c1645a64a80d28c08a69b23a30da635340054061497c00ba442107e2f130682c0c032296c64082e03c63472dcb64a060800a674513d0e252d08c584d17801744905968860e012903611732a51a487929d3645839481a0c009452e091ba19ea897b156107f632b838ab6ca7834a33604c7830038bcbe2847a0d4e3b3a02c6405148b4ce753f80174ac50248be3f0b23dce117305006a94e0649600411d0aa310b0121061344184c061599938194cb593c1a51b10fec34b060a8f64ab2d108f2b9f00a294dab400ba56281245f1f8a02c8f0f2e572b75a9c02462081cd2667481381865449350c4605924b86f1a12c5c0800834724545a282ca481a1cf238048f4f07e62288349f6b260322e03a74cc31300aa102d3395cf8051482c643b3a26d5a005d2b140924417c7e280b23d6a62082d83c6547ae4b84c060880a674513d0e252d084564b17001744904970860e012903611732a51a48791160e131f9b022a74d9ad2a520683002514b8246e867a9fd8cae0e2adb29e0d28db09c0c9560c99321a4c226031d4fe051482c643b3a20d4e9b5680174ac50249105f1f8a85016842e0dc125b078e2925c970980c110149685109604a2d278c0e636002e88a0d838796e5b5cae4400538048465937a448c0b253c84a2d398d81801058c800ba4417ca848220fc10f20103c86131fa90366c08a9d366b4a9481a514ba19ea897b1560c69308980c2b3327032996b2a5f09e0d28d887f8285e08ad5826d5a3b3a02c6405,
  0x141b20a69b533d0600717c05624f2892436460a00c5a672b9f0ea7f12974e6ba038a81a3342aa13aae002ed24612e0fc30167a19451094d3d000bb53249085c280fc621a0b019e824033bc3ce82892436460a00c2f0d14c294ec8410550abd09908f0133bafd7c1f5eac902a6199b41231018a05a673a9fc00c059248cc5d1f8621427150180cef139843655343e8a29a5206d530b45b312c184a934a64a002992466160a02e12044351c62081281865449350c4605915ee4f18030020b1c2202c874b9401a554e1251a0054a28cc520442d1c62081281865449350c4605915ee4f18030020b1c2202c874b9251a5006aa036554b295f46c08a2d98692aa58301a022549a53250748e1601855d01f12018006b310144c00592992466190a430120400a14081b9c86a535a07438045893c3646002c8641e0aba03ab5392c49e360405006352985c8e1c0206caa687429d90820aa157a78099dd7e1f122f83e06002f56481530ccda091880c505c079851e131e0c00e2f2f8144c2885b05c22d339d4fe5f5506618b3672382e8d5b245a4c7720019aba490fd1e1e5cae56eb538048c41039a4cce9027030ca8926a188c0b22a2d481b54a70a80d53910a294083c0d01124970de34258b8da57040043c04058e04e250d888a64a0e91d10ea010002d0a3e23c7a75068cc0e2a02898d6621598060071797c5a67002e924611f8a51e4f0a00d608a0b928a50d3003cbb0b2faa8330c59b391c1746ad922d263b9000cd5d2487e288580c2e4d0a9252818280352ecc2aa6514881699cae7c3a9fc00ba49184a43f140621a27150180cef28a504e610d954d0e853b21041542af426423c04ceebf5f07d7ab240a98666d048c582e163b905a673a9fd66ce4705d1ab648b4800cd5d248ba3f1442c1037390d4a6b40e87008b12786c8c140187cae6c089ad2a528585dd019860018cba5929924681904810e81030db8c56a2c03a940c2d4a297270018cb24906618dc5807584205a9458ad40c00d28180a9252ecc2803514b82aa71501b52be82ee80031974b253248d05209022161136a58d63e2a034200228a681e4300294d052093e8226d4b1ac7c540684004514d03c86a40daa5708b6625830952694c94005d29924680b84810e85c9c024b80f1bd22b72d9281820029350c232c9181645839cc6c4f180945a0c0082c70880b21d2e500695538494680174a94514810b87809c4a2b33045da0200271e41b291b4ae0712282083204079f6ad5826d5a3537014525e0798510373922d98b40ea5830b3282549a53250591429742edf4b166975522d3395cf8753f801248d1fad87c10011a8220f219a4aaa40d869de137729d1846059150aa94e1b52c492d1501a0a009452e091ba182c897ea85e49d57215500d1981c54005d249147430958a42c142203cb75c2e56c6e0919020734999d204e0618d104b429345e711a801744505a140c27320acc0980c8c00e9b6b8bcd60050a7058287907972b95bad4e01231040e69333a409c0c32a249a862302c925c378d0962e040041638443a8f88f1e9d41a333003cbea722a2d04e65206d529c53910a80d083c0a29413894362234044040015980da57,
  0x149a20d4411c058045a0d285b49f502b03856072bd8c5b4f9f8287b60a48b0a31a9f4ee3a049a5281524a5d983d3d9401a8a5c155381322aa05ec7720bcd0593e900143f4790d0809188e4e699562ad5eb3672382e8d54a45a40066974a42f2685806940c0661800632c92c920a160226d319ac7c2a0304004293289cbc0f1d268322c03a75b031360014698340b824350da9d18a54d11858500682802554c834728a0b21d949217a2624b3672382e8d54a45a4ab57a655881530e4e63336824620314100143f4790d080066aa0ba5217b5188204a06186a34bb0cac0e3f43cb6a251444330c63b90b27d200287e8f21a100628199b502a64cab156af59b391c1746aa522d20033550922e9485e0b22a14925a5d8b00046058b10e4e06120164b48914b06e090800a735d094ba23161345e711a8017646058b0329d3326dae2a0328034293127cd4272f1a8222c039b47e311e048040f201d026795ea102a836404488a60da9534694a1401a552586222a387aa5707f3c22c723c04830023b3d02c702f34164fa774000164aa4c2250052208e064080144836a722295f4100104c7e6c089a4aa1a020748e1601855d01f12018006b310144c28030accc9c0ca6daea00d27cd4272f03c742c038c6202f341dd0000592a144984014882320c00a22133caf4ea40420541c0241b2022445306d4afa3495434040e91c2c030aba03e24030000a261442c263c002c950803b14864310c00a20143eb14f69d56070ac0e57b6cb6a2002a9467e2c43c26795e9d480840a83804836404488a60da95f469308980c2b3004c780054200ec52188a21600038900a260f01050060e91c56600b00c60070c92c5e3b0d9544e612a0342002343e8a29a0790d481b54ae14ec8410550abd09908a6983c04d10163bafd167b5f07c78095eac902a61c9cc1231018a0b90e56b1476773e05146a23fa7cb40e59b74b2a46208186d343b28f6c10a931248f3a9fcae7c1699d22d260b858ee4003347e8f5b99a16ba5c001528a2902170040e94c36221a02004001b9bc0e2a3003cbeaa4705d1acd199c1601d5a9443e480c00c2f0d02bfc00b25628920863a17058148707972b95bad4e01231040e69333a409c0c32a249a862302c925c5da48de34258b8422b040041a333003c8a8b2fa9c16385206d04e644059529c45a64a80d28a50d01153910d63e3695c21010f0103622010000f0a299283a4702bfc00ac512410c742e0b02f0d4393818480593524472c9c02422029cd74252e801766e251104092552382e5e07a35f6611507c4800481702e07024281e617f97c52291300158a22e0b00aff0d27daca179260329d330a80c2712808009b56814525e07985fe297c9b4ae0712078080056288b82c0e06821016ca7834aa0e285e4af58a755c0056288c22c143fde02b3009dd630039acc42f2f8144c00360b0521a08019f2f008910da57533e43c040d88804001399056600289930191801c50f24db5c5e6b503f510e94b0612a4d299283a470b3d13aae038a8c00f2ec28ceb75d23c330c59b38beaa4705d1ab648b4982e163b905a672b9f0ea7f00335243f47bf5101650bc90eff14898090845a64a80d,
  0x1171f0603d3a81c54600797c18a74389cbc0f1d1dd0040050fd1e43421745e0066a485a100d28d44a1761681c572cb1dc8593e900143f4790d089f352bd62600797c180f1d1745e0066a48f82d180000a260188850060d01056630f95cd81134a503a47280342cf629a600092449a8a82603040226d2b9a5281e7d9401a167b14d308805a1c6e08008340a554e1251aa8731ac7c100104c8478099d57cbc0fa302ebf59a3d5483538ece80b19014529169305c27740100143f4790d080066a48be0e06164ac0e3eba8b69f1e9ecfcf5450598ee42c9f4800a1fa3c8684003352488430e8161031a38ceb725031740532a249a862302c8a34278c0004806814e83a7a9781e7f4f985f85a0715cb27d750f4f68a0b22530520695538a80da9d0e9b6ba80349f3503c742c42a95164415a1c6e080082cb60d0f28cb85124b1dc8593e900143f4790d085d178019a920a8781e5f5998550be0fa102abd5f2057674099e484120120d901122305c27740100143f4790d085d178019aa70721cb2567ea85b47d629801eac7f97c52047384488a60daa538540694d3088428c00ec7720bcd040050fd1e43421745ea32e14492a54591056080082cb60d0f0019a92160550a65143bd34fc038a8c00f2f9d074f53fa7cb40e53a6cae5929034faea2aa647a7b450598ee42c9f4ba2f0d919465c289250e3704004165b06878263c1801c5e68200287e8f21a1000cd492205815428f06007093bc5a6a149953c1a4d3f142ec2b964faea57ac47a75038a94e8c3003c8c2c448e0be3263b905e68200287e8f21a10ba2f0d919465c2892400cd49054165b0c255a89761b10407e0a30d467b4e8018c923e15cb21031a38ceb725031740532a249a862302c928d5404826423c04ceabe5e07d7eb341a9c0a292f03c8a34308cc9e3060b845e683ba00800a1fa3c86842e8bc00cd0a8343c07168e862e70700822e6002a10474170542404092e4e0125c078de915b96c940c100149a86119644a2d278c0e636002e88e0d0287972b95dadce01233040de9131a396e5b25030400532a249a86119648c0b228d0e636278c04a2d06004123743059129829034aa9c24a3550e60800826423c04ceabe5e07d7eb341a9c16322f03cc22e3e05116cc3fb0d2c184ab51882061a8cf69d078e8ac0e1601cb6a2189b182e163b905e682c9f4ee80200287e8f21a10ba2f003354692281716e667baea0e4f180008a0d1a04ceabb3c90900150900906c8089114c1b52a2c882b54a70a80d04004a698058e110ea42aa07a75068cc00923e9d8c250070b83cb95cadd6a700918820734999d204e06195124d4311816492e2ed24211592c5c6f1a000880915b5188204a06186a34bb0cac0e3f43cb6a25106942d74f9a934191601d3a66189805406148984eeb020000e240f3a036460a00c330c49969129835a542e4a290bd66ce4705d56af4cab11aa91c9cc666d018a122d263b905e682c9f4800a1fa3c868400334ba2f0206caa1d119a02204001b4c607138a80c293289cbc9a0c8b00e9d6c0c4d8a20d285b49f502b03856072bd8c5b4f9f8287d3b8e8123d3d87c908a0b0600687651ed8215260bcd0593e8015498,
  0x170a45a443420019a0b8501800051300c442803068082b3187cae6c089a528500695460272f0b03c6b1f0401891691745e1d2394c941601864201526248160066a7818be5e07ce8e65facd06a72f03cc23306004122b22a2c16385206d101654a71169960b84ba2f43b29240b5391000cd2a844602b040048a8b058e1481b44059529c45a64a80d28a50d0113695c1a330f010c00f0d888beb3010017c1f03c297abe02bfce90d56b69401a519b0600748b4982e1179a0800a1fa3c86842e8bd0eca0e91ca64a0b00c32100a931240b358f94e440803000cd4f0b03c1a50b69466c5603060073a9005a3a070085e68200287e8f21a10261e003353c1006059123845a641401068cca80d048acc00f28a688a8b2facd481b5f07d4e875eaf81e3a3a04c580754914f242188f182e1179a0ee80200287e8f21a10ba2f43b28a64a0b00c32100a931240b00334261e0da9534a9229401a120114d2a111f1a8226d318a80ca74389cbc0f1d0b00e3136288349f501581c5b4f9f828a16d1f58aac080a44c04001a4aa0311068081d298d010373781c54600797d548e0ba359a33382c03ab528954961f24245a42f34164fa40050fd1e43421745e7b60acdbac41030da69205b1dc800668642035513fd3264169784c061598c263f36044d610179a0800a1fa3c86842a92cd2551489808000188834040e94c68081b9bc66700f9200e2a3003cbeaa4705d1acd580756a5159b75882061b4d240b63b9122d22e8bc00cd5606420455406c240253a1c1e403a0314a9a28034a695088f800cd561aca8103628a1c30038b4740e0104c847809a45a42f341dd0040050fd1e43421745e152621d94b36eb1040c369a4816c7720019aac3a040184e0c00d2c180b8c12ac23e02c2a1e00335240b0695610514b85e1486058180083538ece805149781e612d80c4a75200980c0e0114d2a29310447c6a06245a45d1784c782b300c00e2d080bcd040050fd1e4342224680066a48f80b0c25dd29526ae9101601a2d3219259501a512e1b4b637379745e150f22468572cb1dc8293114d2a752003804111f1a818131e0c00e2d080bcd040050fd1e43420019a923e184b6521902035021a9c42e50591612ecc450590e97003192488361446c142e1612ecc599c514161a0210e9719948a00d0d400aa9614988a695038a86e6f003192488369acc2142da5ca00d43058a64a45b302c034b160330c599c468082aa5866523604434eb349844c061499534fc1b9bc0e2a3003cbe0c2e8bc2a1e15981466c1801c5a10179a0800a1fa3c8684448d0ae5963b9000cd491f0d40c0da9d36a9469481a48029552c0c009b022514b8246ea5219a47a8605838183b3a02c64891a0019a923517c181135b94da570d8883cfb01000d23d4605c0f0a070311eaa028a4bc0f309d478091c9d8f4143e8c02c033fb0c324e4b0612acb1d9e922d22e8bc2a1e159806007168405e68200287e8f21a1000cd49224680f308b8be0c28a501e3d34044da5735b943c040d888040003c280aff56b1522d23ba00ba2f15981466c1801c5a10179a0800a1fa3c86840e91c00cd491f42e301f1a8201001155381322aa036a54d221d450,
  0x1601dd00c00f90014bd6f8fd04433f320425a0732dc6595231068927aa1c6e08008340a4946aa036a5219d480894c29d36cd058017c7e2b14c740f052100c27308a4be68088b80e6d1f8c47800350b05413180081e40098f0e8131801cf2c03ba005e686007c800a5eb7c7e82219f990212d03996e32ca797eb3620d0f8142f03cfec630ac55c1c56a1186d33db052430088785a6a2ba8156d96682c009f2e150a21e099dd7e7940af83e42052f5be3f4132042cb68a382e8d66ac0b8752dad5bcc61031548413e8a4ca5807268325b4fb05689d572455685540dcde07151f82860079f58a5f5815d40996b29534cd0580184ad4f9e8b85108212006c8106dfc17282c83a005a2c0a23614018b81b53b21524541054240240aec1e400029108750816c36a7642a48a820a84804815d83c8074099e5024205104fa580716d4ac62c1dd7e97662f83e8a0b3056885542cd9c897e9801e8e2da85b45f582b038af182f5be3f4132042cb2e15d40ab6c85492874ba9534110f33416004fa48b854288c0040f2004c7874098c00e77400bcd0400510cfc79601681cc00f96548bf59b10605e079fd8c61588b4d4575021d2e110f0fd04bd6fb2042cb2e334160057a7d245c2a14460303fb195c1c5696d8ae347b445a6a55b650e970887800cb4fa48b85428972006c8106dfc1726a50302932ac59a9766268328c0ba282c9d5724556373781c54897e9801ea16d17d605750265ac874b8015a9f49238b8512d9c9681d1b02162dc1994984200d4058ed5599403a474b0602cf64ab2d10f556ac076741a9b8bc0f51b6cc2b1003115e92431f8b8541604060f544bd9263462b8d942164b7d781f60b00f0133fb18eabb5707100155facd5ab041a9c76742f03cc2ab480c02e1e42b243e57519b086695406cd8111801d4e443b904d63e178ec5a6a2ba8156d934a510e9752a699a0b0027cb854288443c0e2da94b29e63080f81461b4cf6c100311267e2b0d01c5b529653cc6101f028c3699ed82925b0f8144141b15baca10aca1c7f63325a0755dab8388c0ba002aad5823d5483539781e611795d40ab6ca5c9c180185c3c8564aa036a722295341f2b9b0226b1f1a528a33610cd230038bc762d351dc82874b85492cd058013e902e144223060a48b07a0a31d4a7f4f9681c593e900143f4132042cb082cce234040cca41a769f58a2932ab0389a0cabd629d570dcde071515d40996b2adb243348c00e2f1d8b4d4cd058013e964818428111785916cc44bf52c1849b04f4143fa7cb40e2c9f4800a1fa0990216584122ab50b68fac53003d58ff2f8a4080c018883404599412a4d0e91c5a6a2ba819a0b002893e86421d8b8420f05c3c2063b7986d35a07524b658b3518171f0298ae347b4482830032d649021040287b609f53c920c1601c976a96d4ac610315c6ca10b25bebc0fb058078099fd8c755db0db8ae0e2002ab00eafd66ad5820d4eb5679781e908518454060015d40ab6ca549ab32833416004fa10ec5c0b810040c599781ebe0f98562bd5f2b8387486ab58a7c0a1fd3ea3361681c3003aadb257500b4d49e0605806190821d947b608549892059745e593e8bcd040050fd1ec1,
  0x153a308c2c050041a3945059129261b887e826408596910ba3d4a9a43a5ca00d29a1caea0048c4727340a997ab22e0799a0b0027ca81043b756512620d0808e3f9e07809493d92acb1d9e932d655b640628199b5902165a442e8f52a690e9728034a6875eac902a61c9cc12312e078aea06682c009f4495020923c1f8683c04a49ec3b3d2202c8b1c830020b1611d18a60daa59284481e580c00fb15c6bf7000196bc5221900562a0e02c100424426775e1d4b6820a8014884401e020901030db8c76aac03a960c2d59e931a2402ec571a3da2ca10b251c7f3c0f01241890ecf4880b22c720c0082c58474629836a944acca0952695d40996b2adb203140246233368e4e68153235525343b3416005227d0c5d0b8411e184bb552634630818aa42c038b67e2102986e21fa0800c94a1f8ac40470287e82209f590212c03996e02da7d7c1f3f05182c021a04f6c13e9dcf0134906074093baf12ecc1e9ecea5b4105514b842b2412311c9cd02a65eac99a0b002a548942e958a41044a1986e21fa09902165b451c1748b3d681d599c4680814be4da571b9500e240f21d624f0d91828030ca254e9b0b9285a6a199b51aa96682c009f2e94c20877132042c21032dc0c76aaf83e9643b058078099dd78820aa1592a80da9486752003804c56e84c60b2740b4d403140ccda81532f5646b4aa9d36140186512172533416004f974a61e0821c2a8564a0d78a80d9d826a5219d4800e0104c607943a5c9c1f240b4d403142054c6b4aa9d36004f974a61908224461c02010001b2a81c4e68088a8606d1f800d42c0f04c043010315a8c752a50305a0724cb4593e90014c3710fd04c810b2dc0be0fb0580434095d40996b2adb203140e4e6bd5905c946b4aa2530cd058013e963c974a6873f1681c4205165484134310402e03b1dbc311e2d03a1277ac49e512486c8c2d3515d4000612c94c9f1f0a02a06430756ade59b398c204705d8aa461b891ad02c03990212d9f996e0210297c1f209a17abe1701ce8ee188f024ef1fc25624f0d91828030ca1c222f3eb14526556071341960ad15eb14eab922ab42aa06e6f038a8c00f2fa194e9b35a542e4a29034a21e169a8aea04cb5956d96682c009f2e1503cd04605d902147b3996e0590757c1f589c17abe19020e8ee1a94c24ef0e01036875a9443e48169a8aea06682c00c05327d20843e1a8a036140642c100321d8292861e828c7529fd3e5a07164fa400510d0278099dd7ebe0faf5be3f4132042752032da20e012382e131facce28d669b02234042c1fc692a8cca4cd0580180903e1a8ac360d8642c10439392c2f0c00c2a460d3b45a6a038a922ab1499534194eab932d60027cc216088be18936506006860b0549e8b1cac03a0c00ad59eb36e82456900bb10404545b0dc48d6831d4aa40db20425a072a592cb41964fa840a90014815d8fcfe744290cd230038bc76100103d0813181fd8c2b332b8389c0cafd66ad5826d5a8f5520d4e3b3a02c642d3515d40996b2adb217251ad2a894c29d36cd058013e5f29a1868c571a49eaca10a1c6ec96f82002bc0f8340ac1601251a7809aa1cc7720b3416005f221047e3a1587411052142679,
  0x12e0585e1747b3922ab59074c00f5893cbeb50a00c2e872e8c16ade630818aa4088ecb00e1701cb67e189a4840a61b891ad01fa09902165a3c5a6a2ba80324b2a0799a0b0027c80302d9d026a5459dd7e4415af83e0800b05688554034660b1c1801e880b17d5487652382e920c245249526a2d32540f235a0bd6f9e502111d8b80e31348b4d4976ab1840c5521601c5b3f108143f4115d40c37132042cb4797460cd058013e400ba1cf4880b0e81287650f4f0920c1f91c9526858061518048040f438e4e6333680c501925a2d32540f044762e038c4d22d3525daab56f31840c5521601c5b3f108143f4115d40c37132042cb47b3416004f9748030048ecf43d3c2202c7e1a21d94920c25daac61030db8b00eacca0952685806151804804b56783c80900b9d11e8d548e4e6333680c505c5ca84d6292f844762e038c4d242050fd26c571afdc08f688b4d45750064968b4c9503c0065a7c808f822b5609b56814525e07985a4960c24da6c21031dbcb40eac59a8c0ba4524b3282549a532505972575000188be5027d1c5c1404172e95d220eabe5e07d12fd60ad05a6a2ba8116992a07800be5027d2e9230970a428693b824ef53a30eabe230b01401048dd0c165e07d12fd60ad10aa8068cc0e2a3003cbeb549930a2490d9182803169a8aea00c92d16992a07800be5027cb8280b0417261344184cf01599938194dab40a29169a932d636a5836460a00c324b2a078009f2f85820b578045cc27309a20c2b33270329b56a0d4e05149781e617a2e914b127a4c981b230500617499751e753f8b4d4996b064966d4b2a538540f001969f1fa4c40c76f30da6b40ea496cb166a302e91492cca08f68b15c65d479d4fe0065a7c7e174986126344bb54fec6630815c1c61b715ab058074bc0f5ab3cc2ab2ba8156d94a9356650003113e912e05d24091d9e87a7844058fc3443b2924184bb558c2061b71601d599412a4d0b00c2a30090081e8708904ec133cb016acf6007d20175eac91aa91c9cc666d018a05a6a2ba80324b45a64a81e47b457ee062b8c00cb4f9d0ba8f2b070086a1807ca836040d4e2b20eac49e1b230016832160542602180206a711b951641d0f011624f0d91828030ba1c3a56350454a43348f4324b36a58a81e199b400c45a27cba1007a1daac61025830c36e24d94b00ea191eb3282549a00622d1489f2e85c2087099e580753fb003e3e052fdc04141b2842c94910cd230039dc822f1d8410ebd591703c2d3533416004f9503c143db04fa774906074094bb307a7b450590e9728034a64a0b249129359b752ad4620818ea53fa7cb40e2c9f4800a61b887e822ba8072732e07886691801c5e3b0821c5a6a003253e5449431265a0c00d32d655b6406281c9ccd63e0aa49129359b75882063a94b40e2c9f4aea061b88800a1fa0886691801c5e3b0821c5a6a2e07800c94f9502c928914d30996b2adb203140246233368e4e68153001649f449748293130a10c040001c481e7400c5033369703ca7222cdbac41031d4a5a07164fa40050fd0443348c00e2f1d8410e2d3515d40c371001929f2a055240e2c9f4b6a5200298c2021a058ad43c241288942b25501b,
  0x106000ba16090443d1229a61102520028f814219a4fec61801d5c1c169795ada13019401a1598d463536044d2614b9383e48018a01231199b4727340a9932ac55abd3e0c002c8f46a2e8f85c280c8490cb85442d167b29a6078094409476773e050fec61801d5c1c169795ada13019401a1598d463536044d2610f92030030a9c92ed5018a012311c9cd02a64cab156af178ecd63e3b90452053da74ac1e2c9a93e0c0031cba1609044e4000389c0a23150183804139843655001a4501e011840c27308ac4e681a81800a20d01446a16d07008ac0e07ca8af630d8107e0a0d4e27d612c83a940c2c49e932606c8c03140ccda99562ad5e976aad5bc9f060018e7a2e8b85015091c81c5b0f000ba582b058221e10b25c4cb68b08408e0bb1dbc9167ad03ab338ac49e340405006372a064901e0207446040001c4e2a0309cc21b2a9a06aa20d31548a15080c503336a355299560bc762902b34169f06000ba590b048226a8914d30880f06006157407cae6c089a4c226030accc40470fd049c0cb20429b6bb2dc6b36ea55a8a00d31060a3511fd3e03140246233368e4e6815326558ab57af5646b1f1dc822902b34169f06000ba5b2b058221e6a31060940c1681c936095d3a7a0a1f44a891c028020d029251a97272a0361801a95341524940b47f632b838ad6d16542a00d28db09c0ca6cca09188e4e699562ad5ebd591dc82a72227c18002e8a42c110292ca80d0c00ca6980a9311025490612ed54ab098c203e05186a33da74ac0e2d8c18add590bc72735eac8b2a13fb195c1c56b69401a51b6138194d99532ac55abd3e0c001d8ba5014858b4133cb00ea7f6007c7c0a5fb8082836508592e2610818ea5219f99a0b0031178762d8c14ac6861681c936095d3a7a0a1f44a894c1481a9727154961801855d033368e4e61f1201800051300c5059509fd8cae0e2b5b4a00d28db09c0ca6cca99562ad5e9f06001645d280a42c2f0b21d948b3da48303c04a55843b3b8012c883e8e04a5a49430800a63a94867e018a072734cab156af002c9106a2e96c7c190b0784c04000a00c071209cc21e741a02214019ad2a172514a2081530ccda031417018b36eb1040c37131d4a2b30320425a070c00ecb419dd00593e8bcd040182a5386d4b06496540f15d402d3533416004f8303ab567ac4e0900b8c8108f550d4dc5e079855c9c0ca6cca372a0a00c1e0209cc21b2a9a0226b1f040040f060748e1617a65ac6d4b1503c131e0acc030038bcd02d35235a0b36eb1040c7529681c593e95d40c37132042cb4190060cd058013e5c063f5101649b050e373d050100150b68fac5068cd58ff3003c080c2facc0625058b17c1f130188e8c60b010abd149894c1b3c04cd4115290cea40348f4da9645a65529c2a078ee8015981466c1801c5e68169a8fe9f2d038b27d2ba817adf640859683200c02c2f6682c009f2e03c18885dbc4ea4044bf4a69b130181c0250bc94c8614be4222f4eab81a33038a8c00f2faa91c1748b3c6e725a075624f4993036460a00c324b36a5916992a078263c159806007179a05a6a1fa091ad059b75882063a94b40e2c9f4aea061b89902165a0c80306682c009f,
  0x127a4c98372a050061e328649603140ccda8d5496d447d62ab038af6da8834a130aad5e9f06000ba5514058ca01058b01a3923a3114165306d127a54b247409422407a783ca04fc1421028f69d1f9f0ac6a43a5c12311c9cd02a65290c8268170d532ac348f41c02098bc22053eb15581c57b6d56af0028cba510b1c8f07e470f01295658ecf4880b22c720c0082c58474629836a964a11207940908143f4132042cb48824623939a054cbd59294860e0104c5e1102a1d2e5525860061524b3416002e958a2400b1a88c1a35050066d4b06496002a8a03c1601195c4c810b0840cb48b15a8874ba50305006a5d98554ca28c2531831d4a5a0724d82574e9e8287d329fd8cae0e2b5b45950824623939a054cab57af564a5218380413178440acd05801425d14058c2030cc302ae859b7588303baf1041542b243e575406cd81153a6cd695199b502a65eac8d23d5290c1c02098bc220563a9400922e96ca6161828cac0e61080b63062b74eebc593a104150a00d0ac963b54324e0f95d501b4b094d81153a6d129835a54a461459ec78091d9dc666d1c9cd02a65eac8d23d5290c1c02098bc22052ca8400a13e974501632b3d681d4805d667147b446808650846e5464a083c041f029624f0d91882800e88c28033b42c09060c92d52b82a0341231199b502a646aa4d23d1599938f2219a4a2611801c5e6b168e81c02098bc22056682c00a145174a4280b18442cb48b2504573e0f81441401da16a95c14d305525a202c1801a1d2e1524824623939a054cbd59294860e0104c5e110290cd2cd05801145d288c450163081856661397938191601d36d7179ad401a51c3cb29e3e050fe783db047809493d8767a44059163906004162c23a314c1b52a690e9728034a69535044d26114994aa4b0f92030030a8bd5245368fc623c018a012311c9cd32ac55abd3e0c001742c1317a74f4142b038fec62d9f95c1c21028fa2556b68b2a120a01129850068ec5a2903546d828a507e674e064d0111601d3665359885e5f1c9cd32ac55abc623c368fcaa4b4b93830030a8bd3e0c0017452160999430976aa5584c6101f0287f6330d467b4eab83856072b5b4595096cfca00d10814a36c0fccec56e905009c0c8b00eb2179d8b49b328bcbe283924c985124a6558ab578c4789f06000ba160a84c5e06159984e5e4e06458074db5c5e6b50069470f3fb0d2c184ab50b2a46208186e26408596d14705d8ede48b3d681d599c468081b9503c6a018a0666d46aa532ac55abc623c368fc364649931624f4f8319a0b001745015099c8ac6a08870086930800d8280f068046a1030dc4c55232042580732da2572ca382ec76f2459ecd058016a92461f0b41e5231040580730dc4572cb20427d62b2da2ac0e2382eaf6d96d44c76f2459ea20d2d03aa16bacce2b127a4c989a0c8d0101401a74cc372a064902a03078c2272f1a0222c039b47e311e0483c29029ac7c2f1d80c503336a355299562ad5ecd05a7c18002e85822050ca6dae9d33280342a0328e1e27759fd860712258301e7424c981b230500619432cdba956a31040c73930d467b4e8fcf8560f164d43336a6558ab578bc766b1f0a40a9f,
  0x1790c00e2d1d0380429310447c9f06001386b17048481d589c16a511902030031a94c2e47002c86c1d0a07102780990814752d904d0111d80148843b0f85e1040908147848104d0111d8b86a856484c8aa80da9d18a54d1a52846161401a0a00955320d1ca88348a0b285b48765224f4ac0e248303a04abd8c97618f4f07e0a1ed3a3f3e158487d082549a53250580aab57a655881530e4e60918a7c18002e81570a888a2d9819862583093609e828400531d4aa3511fd3e433f1681c59523105e3f1200c5009188ccda81532655853252549ab3280580a7d08000ba56120ec5c350822426455406d4e8c52a68d294230b0a00d05004aa99068e51416449e874091e9e1441a3f0d10eca50a8524182c0392ed52da958c20048c472734cab0a64a4a9342c0561b899021658bd3e0c6682c00c42e9585e3b170d4208909915501b53a314a9a34a508c2c2803414012aa641a3945059127a1d0247a783f0d10eca490612ed563081441a61b7142a158074b00e5ab3cb67e4805c840a62b8d1ed120a0c12311c9cd1aa94cab0a64a4a93566500b0147e244f83000cb2e9585e1b53a314a9a230b0a00d05004aa99068e51416449e874091e9e0fc3443b29241854b252ed5420558c2041af186dc3b04d601d3cb016acf6007d201762b8d7ee047b45942164a08ea7f048c4727340a991aa95eac8a64a4a93566500b0159a0b00174ac3f1207562dc5ab3d8420480418ae363a94866965084b40e1801d92822b9f05a671f0905e6b5006946db570715ac52ca7956af599402c056682d3e0c001f4ba1022298361017a9534500695448a95c22cf63c048ecee39398246253250580a003e9747c240206caa1f121a02206001acc405130a00c272f0b00e31349081441889b52c192580c503336a054c1d23acca0a95c22cf63c048ecee39398246253250580a2f358accc9c0ca6daea00d28db6ae0e2b58aab57a65589f06000fa5d2a8f8481135988da3f140182402139781e3a1601c6269210288312440590e9734a500628048c4666d40a98a64a599402c05459ec78091d9dc7273179ac56664e06536d75006946db570715ac555abd32ac4f830007d2e9447c10179f0ac6a1f02882803b04cf2bd4205506c85306d52b8459ec78091d9dcf8143d938a63028168fec6570715ada500688669518d460071797c50615290cea40348f45a3a07008262f0881412311c9cd02a64cab156af4f830005d0b015c4c210315a8c810b1d4a940c32d225a0724d82574e824623939a054cbd5929486554b1b0226b3116542a00d28c6a2f2f8a0c299561a47a0e0104c5e1102a1d2e9727060061524940b4cd05a7c18003d9742c4e181681c936095d3a7a0a1f44a894c0e4e659509fd8cae0e2b5b4a00d28c6a2f2f8a0c299561a47a0e0104c5e1102aad5e9727060061524940b49f06000ba530b0c192a80da102aa74da0d7852069d8b4815329486554b1b0226b310a0c2691e8380413178440a002e9402c5a10b2dc0c9412f83e3e053058043409e1208564aa036a74d9481a5532944e441340b86aa20d284c2815326558bd591a47aa5218380413178440acd05a7c18002e8a02c6138ac83ab50f0d010b1,
  0x12e81400ac512410c741605cc2ff2e81400ac510b00a21451740a005d2c1243f0b06842cd0580194c8058693e0c00289400c079740a00301781e133aaecee4140054200242b2426455406d4a8b220ac1001068e514163cb014e9b44a61801f291697eb341a9c16325eb7d902165b8d9a0b003150c5f1f038b29535194a45a2f03cc2285eb7d902165b8cba056682c00c51f0501e28099dd7e79212f83e12143056885542f5bec810b2dc6691e9d480a521b341600629847c14078a1d47c2ca4c9814140f4ea600797cca856484c7ea80d9b022a5219a47a0e1aa9d36894c1ad2a52308fcf8bd6fb2042cb719740acd058018cc52b8d4329d6c264c8a20d099e6a1358b89c79603003ebf59a6d5a131f9b022691ea7c18005e1a8be3e0799426755d9dc82800a84004856484c8aa80da95164415820020d1ca282c876524a1818018549eb00e9e580b567b003e900bafd668f5520d4e0b191781e611aacdba8d682f5bec810b2dc6172522530a74d948c25d02b34160063314ae0e1a9203c040c00c3a1c0a8d436263bafd7c1f60ad06e6f59b757adf6408596e30b928d695291859a0b003198a612b8386a6549930a24900318ec612b8541c350d28c6aa179264c82d2f0bc762603040042b3184c7e29131b02204001a4aa031101c549d5727c180035184360e130b8f8590031924763095ca00e328b8f85949b290c16448e1169905004a80d048aca29a22a2c1e43520405c613bafd7c1f60ad10aa8068ccc00f2f9687e7c5eb7d902165b8cba056682c00c66295ca4610694492554b050506c08a9486691e838ca6b1204c847830aa45e85542755c775faf83ec15a1801e5f2d0fcf8bd6fb2042cb71b34165d028018cc52b9485c61171f0b293652182c891c028020915915168b4ca90365406a9c88514a0400468298346600632a0ec612b948240e328b8f85949b290c16448e1169905004a80d048aca29a22a2d481b53b21041540aec1e4e3a04c7e7c068cd0aa80031950783b184ae52171840c293109cbc6a088b00e6d1f8c478122983c9c2f35a8034a3239a4622b1807ca836040cce01527ac03a79602d59ec00fa402ebf59a6d5a8f550d4dc0514acdba8d682f5bec810b2dc6a917a7c18cd058018a5f290f8b4445306c200252be800a834148240e298288280219a4ec131801cea40168e800781f0b81e4e0da9c88a57d04004131f9b0220f1d0b00e6b310bcbe280309cc8980ca75b0313600150a34d1a0a42a2380c324b0b91ca80d0e010a2940d954006929078283106954965181060061723870081b11008006d3181c4e00290ac3c14020c0440200068080713874ac2a031a9e62732260329d6c28834a1358a4be2e038c4d22d1d07ca842050380436041050011208cce07609ac03a79602d59e755db003e900ba002abf59a6d5a8f5520d4e3537014525e0798450a54d1a52815249401a8564955381322acdba8d682f5bec810b2dc69f061740acd058018aa9290f85e1a518d542f24c9905a5e1301852260200006220d01056630f95cd811358903a1c17840eebf5f07d82b44eab86e6f038a966dd5eb7d902165b8d3e0c6682c00c552210d0611f05024280d28cd8a1,
  0x156b6966ce500303e574705d466c360451ad01801cd6246402c5e1065b80eebf1f9f16ade630818a2f61a8c5a3a348f54a43038a86e6f48aad3aae09bb94e053a9001c2542aa0c00f2f89c00bf2b800921402ab5b45006acd9ca0061552c8e0ba8cd86c08a35a030039ac481321320162f081e026cb701dd7ebe1f21c6e080082c58534d91d183f3e0b474691e9d480a5218384a0d19a15509155a755c600797c4e005395c0a184ab2d264c44058280345a64324b2a0342e5028971641d58b35181747b45940b1497d92df17139781f3c9987e7c4bb556ade630818a2f61a8c1c25038a86e6f48aad82b429a6d0e3704004162c23a301a333003cbe27002f94e571f1a9529c0a00ca80d0b940a25c590756270190206e540c9203c0429a543a560d888d41101000da630389c54061399130194eb61440c509ac525f17138f2665facd36ad1a9b80a291f9f16ade630818a2f61a8cd23d07094005f2b89c26755d9dc82800a84004856484c8aa8129e4ccbf59a0d4e5e079847c3f3e000ae0e1287562705994064080b00c6e540c9203c313414c263c181b4a6250a9a96ade630818a2f61a8c6a6e2f03cc23e002a0ae0e129c1605c190206e540f0c00e27151c8526235044da3f0914cd29428034aa6d028a46a6e4dab400b45417ca4300a038da07179ac5a5e500304c065191c00a84d1a0a430150a0e407169785e6b13019400c149894647350445630348c43e541b02066705807566500b00cda960c92c0a291a9b936ad002d1505f2a948601436850fe783e89478091c9e50c16458e41801048ac8a8b5206d4e9b44a60f69d4bb558c20628bd86a3058c87674002a0be572989436a545a9d3644159481a0800955320d1ca282c873c8e0123d3c1f82889659f584940c24c9851249ed3a976ab1840c517b0d460b190ece8005417cae153502d92df65a0d781f2002982c021a0400be3c8f8cc16438dd169904004a80d058b0a69b23a314cee0900822413b04ceabe3ca05781f210297ee020a0d940b64b41181747b3912cb5907528185893d264c28924283e60ad122ab42aa01a331f9f12ed55ab798c20628bd86a300184ae0e1f008224109bb8ec133aaf8f2815e07c840a5fb8082836502d92d04605d1ece59070386553a6ca43e1f9f06e6f42aa122ab60ad000612b8501c3e0694604552586dfc180185ca0b20eac59a8c0ba3da2ca05b25be6d1faf03e12012fd7e11209d8b6a9132946a3f3e25daab56f31840c517b0d460d198dcde855424556c15a000c257290501c3e099d57c7940af03e42052fdc04141b2816c9682302e8f672c8381c0207cae6c0886c4c694a1dc826b1f1401a10011553813228dcde9155b05680054984a43e0a0384c1849b292a4d430582c03448e116990c92c14012a034122b28a688a8b002952c520a0306a16448e1169905004a80d048aca29a22a2d485b548bca6653bafd7c1f0e87182b442aa06e6f068ccc00f2f9641e2843b282a4c490612ed5630d57adf6402d96e359b752ad41f9f000c52b8bc84780984804752d84488a60d80150a4421d81c5b0207c901b13060066b4a85c94003094c3814071961c5d0280164ac512410c74160500b0d,
  0x1509601c5b08315c6ca05b25bebc0fb05680d199449293260500857000017c611f07cbe28778b89c2d1d03804137706c8c51248500807152155011209d826755f2f03ec15a1e4cc005f298c23e11a308c2c5306c140154ae012374305916cc44bf52c1849b4d2a4d2992984200b00d8ede0c94542a15a074b00e58b354ac72d8411817400558ae347b4506bc6502cec1364b7ceabe5e07d82b448aad0aa8068ccc00f2f88d66043c998ae00002f87c140200c32240b9290c592916988102d038b2a1500314622078f4d02356ac106a71d9d06a6e058c8ae00002c8f05f1f050462063b7986d35a0752418589c12a4d190202c031b95032480f0890e791c0258aa44bb0c7a782c038fcc42da88ae00002c958a3411e0d23a1a050142269a48b0c21025d86c76f1f988b40ea8818b1382854232041601c372a16c201e11b14b453128d4dcad5815c0000591e0d05f1f05046194eb613264510304cf3509ac5c4e0700822413b04ceabb400550ac95406d4a8b220ac1001068e5141643890263f36044300353a6d129835a542e4a058c906a74dab400b23c1a0be531f0504aa150030b00e51b10b6a53f9e18d0c1e02526ca1c9e4767456ac0ae00002c90e5f0c89004112083c9c76098bcbe755d8a00c800a89cc8856484c8a980caa08e9d6c28818a1509601c5b080ac60c52d014528353a6d5a5700000f0682f9487c1e0a08c602a0314d2a29311a8226d1189cbc691121cf238048f4f02c039f9883134a8818420528542413e9601c5b082b5609b56a0d4e3b3a02c6405149781e610203c9c2f0287c901801b15ba353885ca0793315c00005f2cc7c14020e4180145058122b44a608a8b2911d481b54b25081540aece81353910ee41080085663098fc00a34d2190478369a01c0a11aed00153a04d0ac93b905501b080894a8b220ac1001068e5141653a6d1298290c40086411e0d21e0a028440b64b89968361080800a63a94867e00310b63e08088d01152b1cda3f40054240241af0224135958ec130e010eabe0d949781f1902182b442aa06e6f002f8f0611a078280e022f9781f3a3b982b442aa0c00f2f890122b0288c8a8b53a6d12980e010240252088a4310d9541e3d34014d610088ec3e480c00c2e50002f9662f0a01594860b24a0a8b1c9cc6c25169f9880c00ab5609b568ece80b1928818a13595c00004417c5e16040104864130193019158c136ad028a4bc0f309bc6c08199c1601029a546a710f92030030b940525f4eb61440c509ac00b3358bc281056a68325e07a64c86137899e6360404c7e33381b022b00285ca03538a75b0a206284d600599a8d02f0286d524553a6c2402290c41e3d00290d21e0a0404464130193019158c136ad028a4bc0f309bc6cfe0d010a6950e9583e480c00c525f4eb61440c509ac00b0358bc2c14083f835001b9bc0e2a3003cbead4d0653264133cc263f36044525f4eb61440c509ac00b0351a05e1602bf834ef0b940a25c5907562cd4605d1ed16502c525f64b7c5c4e5e07cf2665f80026ee5381582b448aad0aa81b9bc0e2a3003cbe273a9005a3a070956ade630818a2f61a8c7e7c0015c00040d8883a1c010002a4f02885601d,
  0x2f84980cbc0f338287c010b8194604540000000090bc00050985004830b9d41213028015000360c00800518107830020002605038b4082f00000600462288187f82a84d657002b43617030ec2c0b0a014269b0c094107302a4c06001780174ba02800e6055bae80a0033828baba028004a080d0f8029301ac40a17030017405282c80c000b8183ab505ac40a00590189e140100162052605004004980c847811049e668089ad2a52181b4c62a0309cc8292fa60322e03a75b0313628818a1509601c5b5287ca8c6100d810c36e0cce0b00eacc04ad0da0c2e3b0b0d42a0b0a014269b0c0b408570031414b5058002802421481a0e011452e1142a19ea897b24c687f4f9681c5950a8018a33604c7855258c00e18018bc0a17282fc200b0a0ec2c57001d412830bb14142d020016614012c0bc0f002b436ad2f03c009b0c29cbc0f0020c2e742f03c003b0b1b8bc0f000d42a322f03c000b0a0a4bc0f00014260f3084c005e07b3d200b002d416ab4802c00610985d1e0b4684c0090059b06007510305e0550a85641d2c0396ade2da7d8c203f0d186d30a93124b658b345a045f840ae00628287c010023426e36502800c505381940a002fc20d165028008f0582d920a0032814821f00400c9051fc7c01001d412671f004002d0241856600b9840a211801ca80d3a900d23d168e8a698070b910f549930a2490a0055ac5179a0f8142002946a23fa7c867e2d038b2133d9d870091d8790e1848aac7a753003ceebf2facd7c042b800003e008e110160500516cc048ad2c3522a2d485b54898a665078a03a1c3bafc1a331b9bd0aa859b391c1746b41900b65b8122ab3003cbeb35f0110e1862040b40e2c84cae00000f828010daa44ca51a94ccaa76407438820a8549e815d83c80b00e9d026b56f25d867940b18407e0a10814c5521f53c413e9dd7e0d198dcde855430dc4b3672382e8d6832016cb70245567b3b0e0123b0f0f4ea600797d66be02000b23e0986d5226528d4a66553b203a1c410542a4f40aec1e4058074e8135ab78f28163080840a62a90827d2c038b6a24bb31440c4505942ec449e8fa773bafc1a331b9bd0aa857ac586e259b391c1746b41900b65b8122ab3003cbeb35f0110e182b800003e1d87896540686006533285c9a0f2025030740987438976a9e5021527b184042052c03ac552104fab50f1601c5b5128818a1761f4ee3a04a4d94514b8e4f2775f8dcde3d3aabd62c3712cd9c8e0ba35a0c805b2dc091559801e5f59af80857000010e3e0c05d1ad048b3d900b5a07596e359b7588102d038b2a15003146c43f9e078091c9e50c2356ac11eaa1d9d0bc0f3087d624f0a010ae00002f87c04099d5767720a002a100121592132283c9ca80d8be06a545910560800834728a0b1e4cc932605008051482c643b3a20d4e9b56ab5605e079843e172522530a74d9484657000017c861f08c2c8965a1cf2940c0e01297618f4f07e6228818a1509601c8b4c96c205406b14b45124a4c9814020ece8ad581781e610f95c00005f1487c230b21c6e8b4c82002540682c58534d91d18a611a25faa1]

theorem accepted : checkW (cnfC 3 34 E0) fk 9 words = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27403

open PEqualNP.Outside.L_lib_27403 PEqualNP.Outside.L_lib_27403.Chk in
theorem PEqualNP.Outside.L_lib_27403 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 4), (0, 6), (0, 15), (1, 5), (1, 12), (1, 15), (1, 18), (1, 22), (2, 7), (2, 17), (2, 19), (2, 27), (3, 4), (3, 13), (3, 24), (3, 29), (4, 8), (4, 17), (5, 11), (5, 30), (6, 7), (6, 17), (6, 25), (7, 10), (7, 26), (8, 15), (8, 29), (9, 15), (9, 20), (9, 22), (10, 14), (10, 19), (10, 33), (11, 12), (11, 16), (11, 27), (12, 16), (12, 18), (13, 17), (13, 22), (13, 27), (14, 20), (14, 26), (14, 32), (15, 21), (15, 23), (15, 25), (15, 28), (15, 31), (16, 30), (18, 30), (19, 21), (19, 31), (20, 24), (20, 28), (21, 27), (22, 24), (23, 29), (23, 33), (24, 32), (25, 26), (26, 28), (29, 32), (31, 33), (32, 33)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  exact checkW_sound _ fk 9 words accepted (col_sat 3 34 (by decide) E0 col hcol)
