import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27381.Chk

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

end PEqualNP.Outside.L_lib_27381.Chk

namespace PEqualNP.Outside.L_lib_27381
open PEqualNP.Outside.L_lib_27381.Chk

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

def E0 : List (ℕ × ℕ) := [(0, 8), (0, 18), (0, 26), (0, 30), (1, 6), (1, 12), (1, 17), (1, 20), (2, 9), (2, 14), (2, 29), (2, 31), (3, 4), (3, 9), (3, 10), (3, 15), (4, 5), (4, 13), (4, 19), (5, 6), (5, 12), (5, 22), (6, 19), (6, 25), (7, 12), (7, 17), (7, 25), (7, 27), (8, 12), (8, 22), (8, 27), (9, 19), (9, 21), (10, 21), (10, 23), (11, 13), (11, 23), (11, 30), (12, 28), (13, 15), (13, 22), (14, 18), (14, 21), (14, 26), (15, 23), (15, 28), (16, 23), (16, 26), (16, 30), (17, 28), (17, 29), (17, 31), (18, 27), (18, 31), (19, 29), (20, 25), (20, 27), (20, 31), (21, 24), (22, 30), (23, 24), (24, 26), (25, 29)]

def fk : List ℕ := [1,  2,  3,  4,  5,  6,  7,  8,  9,  10,  11,  12,  13,  14,  15,  16,  17,  18,  19,  20,  21,  22,  23,  24,  25,  26,  27,  28,  29,  30,  31,  32,  33,  34,  35,  36,  37,  38,  39,  40,  41,  42,  43,  44,  45,  46,  47,  48,  49,  50,  51,  52,  53,  54,  55,  56,  57,  58,  59,  60,  61,  62,  63,  64,  65,  66,  67,  68,  69,  70,  71,  72,  73,  74,  75,  76,  77,  78,  79,  80,  81,  82,  83,  84,  85,  86,  87,  88,  89,  90,  91,  92,  93,  94,  95,  96,  97,  98,  99,  100,  101,  102,  103,  104,  105,  106,  107,  108,  109,  110,  111,  112,  113,  114,  115,  116,  117,  118,  119,  120,  121,  122,  123,  124,  125,  126,  127,  128,  129,  130,  131,  132,  133,  134,  135,  136,  137,  138,  139,  140,  141,  142,  143,  144,  145,  146,  147,  148,  149,  150,  151,  152,  153,  154,  155,  156,  157,  158,  159,  160,  161,  162,  163,  164,  165,  166,  167,  168,  169,  170,  171,  172,  173,  174,  175,  176,  177,  178,  179,  180,  181,  182,  183,  184,  185,  186,  187,  188,  189,  190,  191,  192,  193,  194,  195,  196,  197,  198,  199,  200,  201,  202,  203,  204,  205,  206,  207,  208,  209,  210,  211,  212,  213,  214,  215,  216,  217,  218,  219,  220,  221]

def words : List ℕ := [
  0x11e02566c31d9f852630e95c00ba5829130863b958702c11021c06a273746007100145e6f12ba934192ab893adc42a0832495a074780959b0c767e1498c3a573b39846e847b9d0ed131ac08a8f5b079722a5089c6a21002e960aa52260ac38160200ae7038c4e02f34a70324c7326dca005829130761a0b044087305d1aa448a38b80f2402cc24f23a283003290342e482894c2a441d02434041e9fc3e583c04ceec3590756adc4e064bea84d9bd581c1701d5e94189a89c0c259d064082aa686e793a9891416133a11260269743a51002c154984721888381a0b046e8040dcf2333a2282c4a06224c04d2e8880a2575085ba4f350c00e2f37a68329d6e2d03ab3618a4c61d2b9d9d2793f8f0123b73a15a0960c24dae9e0d28d5e5545998204805a55aa655597d4a47469050e00582a948a04c23d0c62220e0682c0439c1a534c944a6880b068088b3087ca400431504a1c7501c6270179a538192639936e511ba04e623a04c00b0522610c783b0d05808749a89c0c1801c9674179bc64084d0646e794e99d141615019126026974525a002610c341609846e8378b80e9a0c8c4d49d33938182a0312ce827310c81074098dcf2792c2282c1e02224c0292d074a2227313526ac0e2bd5260079749a1b22050061926108143f41a002a83409dcfc172400160aa522610c842f100763416021ce01068c4162d270305006259704e59100144a614538456674e06536e5002c148983b130682c11021cc061596c4e6212014e81310b74f2c4279a9681d1801d66db179bc5266002c136761608810e50288ca2252d870082a0307c8c273106cac18019d02615251dcfc17240f8143a0490d0a3d412102a816720d3e920c1601c976c96d46a20d27d5a6208255aa65559050e8e6f885ba796213cd4b40e8c00eb36d8bcde2933268329d70a844e3510810008b6999d64494881c56005dac148982b0e05808013901e5d269854c1401a402e1724235183a04910163d7197d2c47451481a514c154aa19232182c1e02224c01d288880a252d8a80c273106cac74099ddbe79620016aa04c2391456240e0582810021be1643a6112602803444df29b8caae242a0832491e024767e0e95c00b5502611c8a3b958903816021be030a9342e4b2e03c80de30a99201746a30880b2fa588e8a0c9250a82002811c56299207ae3522302e5c07a45bc5f27104961601854881a021852e1f2a801408e42158aa1c0c3880c272c8a45a2002828022330094bc0d18a202c4e0621cee4b3a0c810373e2a036a739134d22e038c4e02b33801489d450d05808708184e59148b44005050044a5e068c49c0c259d064081b9f1501b539c89a691701c62701599d38194db6d641d5ab7c466047a34a68a440588c0b43b448a8f002dd60a4502611456240e0682c04381488c0b9701e614ba45bc5f27104965406a15041601864925129854883c04868083b3f074ae76099d4c426030acb61f290900a216e93cd430038bcde2933268329d6e1e588005aa81308e2b148702c11021be1a4fb5d46a349060b40e4ab3cb29f4105502831f0292ed621a2000a048a10ac406f0041630068b8980c15018965c13964004e1408410dd,
  0x10288516610f948680812014667410970940c269a4ee63119685c07140186273278c4562e5406c180153b2416363e050f6c51399530f239b04fecd04bd000c1521587036163c9ea657b0016ca2441d8ac501c07808f740a09063a0490c983d24861da5f52a39ea0051220ec642b140701e7a8000e2b01899741e4f06972b150ab800b65119408f65919820ba7798d544675a302e9174801448e441d8c856280e03cf539aa0363003a9d922f361f0286a089ec6a69191b5767f6680182a416025e81e5d8ad6eb003000c41032ab80a2733ab140e24805d1ef346a90b80f2f9382c035cb482a4430a5c928b4405834042a3a916610f9484805439dc062010b7464081498c3a571a9d4465d3b04c98f1278c546a342a08f27f0c924600706004b40e1e0245e6c058ccb23c1d8e4d41108008eac234ad81e3e583c8264336aec00c152260ac381b0b010f20d27d5aa11398820040019d640715ae83cb74791016655591d1a005c2891e48013cd0282418e81243260f492187697d4a8e0ba45d21f290900a23799dd868d552c83a62082d5b82b339955c9c0ca80349b37a8d46514c084be2e039681c860b0c5e2594e224f04d3a9c024340427c4c6f118cc40027222da667592e9e4736080182b052260ac381b0b010f24190c988340a382e18760e8129174868083d3f87cb078099d4c426030a4b41d28801448c3b190ac381508de6f11801c9a5d179b044e0350450e7734acc64085539c6a2102000062337048e29c2c038b6a3038a144ee36aece6c10030574b052260ac381b0b010f2781e02677619d4c4b20e8980cb56e0acce9c0ca6cde2e038c5e28930134ba292d074a2227700174b05228930561c0d85808770206a7b199d14c1b250315273279a800a4260d862f10f2e562b747991d24405a41d64777925d08f4190c988340861d851298e8121a020f4fe1f2c00174a2441e4ec561c071e01643b45169a5b078a80d5ca40a68a002e9105023bbc2a8141a15ae3e05255aa4143801448f4115884830aa050683408f8143a0490c983d24861da856ba55aa5f529050e8e75a45d27761ac83ab56e270329b378b80e3139aa036655891d20a73d87ca4b80f0d0102402adda2514c0ccee212fa19c0005d2c148a24c15870361608810ee079852e5d269501a140194ca81722870081b76000ec5e280e03c18768247a7f1d920f0130b00cea560a91000761c06c30ec0d27daea15124830580725da05b50001449442959ae8c2202d181724ba00090471d8a0461c079d6040e91436560b00ce8130a928f27f0c9247c0a1e02482841da05041540b390aa049060b40e4ab60b2a2500693ead310412ed633ab0868800289227632158701e748247a7f1d920f0130b00c324f3a9582a443003c34042ea90be960e951181729035228e2aa2c008e3b14092380f3a0020d1882c5a4e060a00c4b2e09cb22002894c28a0b0acce893c134ea9c0c8d1cc9b729ddc0005d2c1489843158702c11021c0ac4805ccc1047a351aa432ab88c0b2e03d40e031ac08a8f2f9396c1e0b00d72d20a910c29724a2d10160d010a8ea459843e521a9ec48055306c42dd549cc9e6a1801c5e6f4d0653adc0c925681d,
  0x111c002af910b7566db14999722a5089d34190200132c52ba6c06233d050dc124eb84fac938af46a7b5306d527c459e49e76038886cf204bd0264339b04fecd00305482c708f960e507008ee7e088e4009b1d8b0441204414040f1f04472b00e8e812b56f8f5048f79a11bc494724204398180170b251281308a2b10058281288028120400a090248b7882844105546a342a80b40e2c8f0200240a001e38002e140561c89428120140c9e607f86006532a05c8a1c8100170a2481004a1401409a2b60f219d4bb48955164880944a61a0207ca4005c289204012870280281034a68a2aa5c8c0b303f08a8c4605d1ef3002e14490281208014014041a53451552e4605981f845462302e916f105088f79a082aa351a15405a07164781001205000f1c0e1f64948ae83cb76894530860b224c01d2880170a45026114561608c28120400a000d2ab88a6e347bcd46a342a0832492d03878092c8f07639080081e3e583909291002ed70a450260ac501c0b0381204009f6b456070d41157aa4d2b63003d60e42fa59741e290356ed128a6156922a9550c16250303c04449809a5d0e944440512be0ba4d1c91c36440990cdabb2ba6d722a02000062337048e2bd39b040e2210b7452664d06532c53d050fac93fb353ae11a9ed4c1b549f11679279d86cf204bd000c1520b02af91c8e81210010f4fe0f1f1e026b0729d4c4772b88ca22603070082b2d87ca4293306c883923801362c1285424087c3d8c81051b64ceb24b06174ef49b50c6aa233ad181748a20840a47a947e4a2f3b428035bb44a2980b9150c160e0112acf20a1116610f94904150dbb0480542a0832493b98c465a1e02450fa1cbe112781a02066741097094fb4eb71681d58ad8d011359b05c07189cd501b53af40a24598fc763938048200240a78de9b078ecacf20990cdabb39b04fecd04bd000c1520d858f2319d826287c9e4b01e0209cb21b298748a20029401a1601895fc554b8649e607fa45fa873b92ce803100c810b96914d32353c08cc0887c10508820aa8d4685501681c591e0400481401d4fa152383c70387904c867f66825e80060a90ac36163c8ce2a03271f62e038c5f200521f89436160a04c24043e41a514a955165c07921e65f52a382e8d7e00170a248180a4400a009fe450e3a82c032aa5c324f00218c2250a3f83cb7582ec5662080180065570144ea06f19d58005c245085620009fa030b938324c2f03c840a2ea907e8600234c0400a3f06c7c0a028027b6283462980c938189b37934d2004e1f8942f043edf429319d8269d6e1e588b40eac5f06d5d9fd9a097a1d4fab31f840040f1c04c860060a9110391b0b1f001058d81a2e3e05054063db144e654c065366f1701c62f1269d4680819be800a44e220fc36160a010fa1b1f0280a009ed8a0d18a60324e0626cde4d348b80e317c894c28a0b21cee4b3a001489c441f86c33160a010fa0288cba216e931e24f350014836188a048087c9851416120150e7710b746408149986a75119753419263c53a70278c46007060045e6c058ccd4114cb68d2b6002c54888360d858087c048e29c3788cb00e01000b6a3038a144f75bb44a298430591278,
  0x11c06825084290814840a90496836785806940c0648c936a0fd0c1e02232101d2b9d9f215238e0123d862220a1b280821223858ec7210012053c0f1dadc52560700800976c96d46071428a0c2732a60327962274e0b40e8c00eb35bab5682f36001609a359609c32160481404830612acf49b510415464290a82002d92c89400f4350c6a248308c84a559e532a2082a1c02215041b2b0f01274098e5f2777a0acb61f290900a005b2c1589a4b200f04e1d088401284804122f068b8940c150189a5d14968004e1308c150b06134ba4b490880aaa0e094c2af54a282c600797d4a874c1752a8e0b9401a914715516488491d20b80f2ee1689850016cac46200a44e1e88035092a9501a1e02145121d229101616848011880291208c3d0d424aa540687808514c0748a860b05a128b6992522005da311080290f4350b0ba454c8f469801e46059752a45449401a552a878085f270748a168492522ba0f2e5a4534c8016c8c44a007a1a85034aa9728a24c00f2202cbea523a351c1748a20ba4d2141c28030c924008c40148903d0b4241239238f60e140185c9c5e079854c43442402e8f46918165d4a9151249489401aba0f154aa19232e5a4534c87808888286ca0200288cba4c0612c5e0800894b60d170a9e81d2b8016cb04d2310077270e8640a843d0565b3b04c48053a95842500d3ad1aaa31040ceb224a452ad85d078caf6500696e294f8980400038886c085cb48a6991a9e046604441800b051268f04e19098240a02418081f23074ae18019d9f215238e0123b840f60e816705c9c920c1781e976b1854c43442402e8f46918165d4a91512507580160a24a230c8522406824eb6b95c76840a838048340844720051251003b094201441420fc94820a8500685410649200401087a168382882841f92904150a00d0a820c92478091d8e4200240a781e3b2b3a486884805d1e8d233ac72f93b95c2e450e0103e552a03400b051230c8522806824eb40a09063a0490c983d24861da5f52a39d6917495e0e00511d8c850230e03c16093ad104205241d641420fc948f52a082a1401979da8541064923c048ec7210012053c0f1d800ec5728118701e0b04a0e0c26974962f1101410011296c1a2e154184305002c1449a441e09c3213048140483400a2985bb450c16459843e5212014365611968e81314018eef4002c1449a441e05426100480906040dcf2353aa282c4c0621cbe4b2e001104e190860a0a20a107e4a21a2104150a00d201742a08324946aa8780931040763933ac820025d3bd1e8d40a781e3b0b9148d002b3dc38041cbe4eef432bd800b6582893488280a83c1a090120007189c05e6c4e064d4114cb68d2b6002c5346c164101443440fc94907585006414223d4a17272082a5e76a150419248f0123b1c84004814f03c76567b8e5f2777a0016cb0512691050230a83c12024003ab5622cc7e780984004753e83c7000581d872127c8653adc4c995681d1301966c31498c00b04d1dc54f4089acd869190b80e08008c4d40d18800d84f16029e43e583801c0243b44223c5b078b00e5dbecb6a32894d45040d010824b0e9142c030c92478091dc1473030f9484805,
  0x132040acfd33ab1201746bf0824b0b00d0a820c92478091d9f8ecec1cc4d1e8d2302c928b2a03572d229a65101630bf90ed131ac08a8f459856d1001ba448051a9d4465d260309f152894c42500a910e6c1259a058e10030436ec50a78345681a8602a314018000589a050013218548803748d4ea63582e5a48f469181649459501a534ca202c8768a2cc2240288cba4c0613e2a4b340b1c22128144a64547ada2000608e437136825830840aa4da883422302e4080a45586608255b0655700170a250a39006228120280280a6cad0337049422738890264339b042a4401ba46a755cb49101643b456d1045984480511974980c27c54966816384425000304721b02c4dd8398a1de26898800dd2353a930184f8a884a04b340b1c20060ad837102d0a19a220282002252f034620b199a82269358b1c26d5d801824f104553656819b824b9152844e71120100007110900a368908cba13219cd821522084a00060a209a390d80a28091ec4473032ba6cdc125c8a942273889008000388848051b448465d260309e310600412cd1d9f852630e95c264339b049668058ccd411349ac58e136aec2a44109411310003056c770d80a26194db193a673e05054063d8d44e2c3fb35326e1638400c1140259a16439dd16611902048051a9d4465d002209a36104481a5371955c48f6aa503093672002a834f9601ca113a5db25b5181000a280925220715a45faba0f144a6854110496160186492152200170b62b0f4381b014442a816720d3e920c1601c976c96d46a279a55aa8e712150419248f0123b3f074ae76760e606574d9b824a1139c448040000dd2071592516ba0f1501a2402ae5a4534c8d4f0233004c867360854882128144a60060ad9121b880081e3e088e5601d1d0256ac41e924f0130c3b0264359adcd411349ac58e136aecea5600304ec380dbb036a75eaa4f870090d8106f118cc407360a94e22c70801823401ba420635519d648c0bae83c9174ae5a4657b221eeb787925d08f41a8d465a0715c760e0120d02111c8e81243260f4921f23061d8512986a00397c9dde82b170300209191a0226b832c6084f7926d8c0b1b1653805121f02870091ed906f5e0ccf4a47084c866d5d9cd827f66801822c709e110ef1a021762b1b8888c0b030008a8f018a400b7281206404878206a781b8891016030010ed1018a56d0045984480511c38430d1cbe4eef4002c13458270c8541a0902809004c2182c5080224f034040dc44060000c4c9e87a8d501f2922cc224028861a397c9dde8005b2c13458270c854220d0480900542b2125e769e4fe19248f0123b1c84004514c2053c0f1da182c560722610976c96d46397c87ca48b308900a005b2c1469a3b1609c221006824a84c2182c5080225d6956c195eca00d0016cb051279348a1507834120243c26792c1d4c41e0209a161d28800ec4e11868150e55188208c7599d644948ae83cb96914d32005b2c1449444990341275aa918eb310412ad832bd9401a51c20ceb224a45741e5b8a53e26010000e221b02172d229a646a78444143650002c0b04e1c0c8421202434123b1c8f61810012053c0f1d9581c976c96d46005b28d1258,
  0x12b06808292d074a2695c9ed96005eaa94c4c11879c2373f05018013eb1816334d410d41134ae4f6cb002f5626c160222c133cb10eeec5a07456e934ae400bd592c0e8088a8d8f81405004fec7068d138193604536db35adcd2b93db2c00bd59a6011100082c660d1b9a8227e0a1b5707d632d03a9a7a2cd86695c9ed96005eac0ee2a043b170b40e9b022b3619ac6676098280279320345c00581d0d02b043a43ab361ad57076099b02279321ac662a0302a16b16d09cca292d00132743413846e1099dd8679322c83a2a032c5b42732a6182b55c1b0226b5a2b038af4a00154a63d1d0d04f143340c2b3389c589c0c820029b6302c6c7c0a1fd760d188c4d40053260f44f143040e2d388bcdea40da6832a9652758e0053260fe305d8612ad84bb41401a4205546af41a10cc10203f126d431aa9181748a38900b32ac48e9022a25701e280351ea55db4caa9a2f03d14162ea9d0e5f55070411557a509c0c449e09a751a3a56e294f89804c13093c300340a002a47299502e451c02438041e9fc3e583c04ceecd1d8e420023ab081e3e580756b100dbb166b756ad0d411349ac966816384dabb0990c00c12186126d44bb411817420551e8741a1080ff48ab0cc1031ac16c1e5d8ac0c004ab60caae0289d411751b0573162995102803093c30030a91c70091e9fc7639080081e3e0990c2e450e0103e583c04ceecd3ab09601d5ac4166b735044d26b16384dabb0dbb000c101304246f4d9c4485607010005b5181c50736096478100103c7cb00ead620b35b9a82269358b1c26d5d84c860060a8c04c16f241fe41422082a85501681c5750a7834591e14ca881401849e18018548e38048f4fe3b1c840040f1f04c861722870081f2c1e02677669d584b00ead620b35b9a82269358b1c26d5d86dd8b98b00182a25000a2e1a50b613ea14a060ac0e4bb40b6a0420550684203f126d44605d1ea548a38bc0f2402cba9522a24a00d2aa694628450580c0044b488e90028a8b23c2995102803093c30030a91c70091e9fc7639080081e3e0990c2e454397c400512c5846510e0103e583c04ceecd3ab09601d5ac4166b735044d26b16384dabb0dbb000c15c80a2c5f43058411444b4971162603116612797896681638400c11280a2c1849b512ed04605d081547a1d06842040922ac33040c6b05b079762b518a00c004ab60caae0289d41160a91d02801c0247a7f3c04ceecd3ab087639080081e3e580756b1059adcd411349ac58e136aec26430030570250145800071401448a20d1c0249f509bd3656819cd8215238e0123d3f9e02677669d5843b1c840040f1f2c03ab5882cd6e6a089a4d62c709b576132180182b8500940516110da240600225a40515001724d1000a28040f9483a5712014465d10b74980c278c4180104b345263259a0163335044d26b16384dabb0dbb000c13bb35e68e7100170a250158a0481e8700513711501a5371864928541001408e2b140903d0e388081f29074ae24029d826232e9d4c4216e93018260313c622b170300209668a4cc9a0ca75b8796212cd0993702c666a089a4d62c709b5761b7600182b5880000e2802891441a3804942ae4fa84de9b,
  0x13bb0cd6b75945897263ac8800881e070280e01c64020b18034684c061b0224f2f1a56c2402ac232238c2a57c72091c580be0faf620998d9f64633101bc466b5b9dd86c121801664a150803c0801c6036a764a94e27c0a0b22c7b65af03ea93e2fd7436891a8222182930187f1b9b4684f18830020b9582652695b2c250331012e4cc12180164883a0701c038b1ec68085347c6e76270309a30148b466203788c00b2250381603959ec68085347c6e76270309a30054a4540614ca8f635138b066203788c97264cb696128002c910740e0381203948309e5e26c74480553b2442503e05034043fb1c62700f96138193c04d36663b98c465a00261107a3a128521c951ed4d1f1a02052631b9d8ec132749cf2641296c66203788c00b2441d056260702807293d8d010a68f8dcec4e93894b62a0302c6627161a822088a9a572bc0f8a4c6bf211d82610011e5886d5c04c80b40e8cc406f11b048600592c110740700e500511c2c4305002209c321309015270faf62abf210400413202d03ab192acd8676099e59a09179bc46c1218011074258380726091c580735f2f83ea88e2f6407d91a9ce46b36272422e708245e2d343048600592c4e86e25c94de9a668b9c2b00eace48b5620acc81f2c1bc46212e2ad2400441e4960366848e2c039af97c1f544717b104e065331b3ec8d36db35adc122f169a18243002ccdc4b1549022695c9b468bc0f83002bf6602c6cc121800fa6a0448c0617240648c3a0487808393e86cac003a8f03814911bd34191738532da002c5384b90c5d6115002f564a63a0b01120089b5706b362d03a2e03ac5b42d37261827b659a572bc0fafe3e3135304860059298dc4f1403a3ec13db2132da5206d601d54af96a4039048240238b002242002fd64a63713c500e8f8b04c0604458565b5e07c48055fae8465d35044980c369b49e6a1801cd2b625b858243002c45c2c140823c1f5fae97b1635044da6d1801c5a68048bcd2b66090c00b1258b9c317169a0122f253849b1d53b24f8143db2d781f5fb34fec7189c1381919880d2b64cb698243002c5549a440803c036686d4a71549f058071b4485e6900299104d180823a761b0209c0c1a9ec9668268c14c1b16470140152b2152be068d0f41404b34e41236044facc38b00d6ba19880de233fb1c00bf5527534681007806cd0da9590a7391e8282e039fd8e3138001509d3e0b23801068dc162d3f05050063db144e6500264f82a0446d8a980c9e8289d381fc6e3003830022f3482c60004d1f09a2c04469cca5642658a2d359e82868089fc6e6d1a03002353a82c604c0613cbc240288e3000582a0f8763512864200f02232c13db2132655206c4c06539ec56641a020f0131b9d8ea5627030340426974525a0e94400a83b12864230f460ac746686808292d074a22202a9ce4252f0b80e4e060b4dc4d49a6032ac0e2758eaf5a8c4da7e0a1b0227b1a9a4644b17801549a3e1a8401e04b34f6a6708d01022028dcec252f13818005eaa8984a190803ce10a1f46c7f5d828023136834686c8b265b47b658017ab1530b011170a1f46c7f5d828023136834686c8b2c22ab388265c22d340245e4a0613d9a75,
  0x1140196ac4159918243002c8f8791302a641e5bac17290310408c0b33ab0928e4805d1b3047a94bc0f2ea548a893093ca00d0c00ca6540b914392a1401856674e06536c64ab60caae3e051401a3db2d46285e07c0c005fb000a244c9b8e0121601cfeca39af862730a91cea7d37a6d3ea113964965c2aa6976d3179a40620190206a751b9e514164397d8243002a51057268e443310aa15a0834225830407e24da81523a0500004a234c0399806536c64c9b8f8141601cfeca189cd501b529e85e69194153a67264bc9f1f1501966c31498cec133c9603c0413964365010440f6cb5e07d7ec053af4e012398940c000289d401a4fa84de9b2b03946d94b0612acf2ca7d041542a14840a49b507e86018a41e383a9f502802092cb72e0e915141643b458243002dd1a881c85e21104c994122c1301856643c04ceec3594bc525a26c484405129846e793a9f400bd5322d106e1c882211558c94122f250309f1f078e0ea7d002f564a637130722897c556325048bc940c27c7c525a26c48440510cb94ebd38048debf5e07d7e42598fc200239a74263d129846e79078e0ea7d6090c008b4416c721c9706536c64c9b8f8141601cfeca189cd501b529e85e6919414980c4e99c9f1f1501852633b04cf2580f010965c1396436503a9f5663f3db2d4ebd38048debf5e07d7e4208008263d078e0e69d6090c00882d8e4421c9705506cf42a1528182102926d41fa19181748a98c12c2f938824b0b00c32460f0103a573b3e42a471c0247b1847aacc8104bb64ceaf31ac08a8f510696c1e4fa85029e5c8a942272b03808002da740e252c8f0763939048200237afc1e4109901781f5a0757eba59adcd411348c8111a3eb24e2bd5306d4a7a018815273369b464081801c6a75179a436501b9e576d3450590e5f169b962da6090c009a4ca209a219682c8eef24a38a2954805cb80f46bf000ba47220c05e22100292c4a9701e507797c9c460585a0e61531251c43442402e8d6a248309567a082a854100174964722100441ec601c5b4e95d42720927834a1139c448a3540120c591e04004132006cacb40e9d22a0f209bd78b35baf03ea40d9dcc66a91afd98a764a6d8c28031f236b16d0b4dc2732a61f6b7688ccee860b2a4f88b308da24240288cba2b17030020b1813018c121801104e2508010fb7d95c76391c03804a113ae83c132001000b98a2d03ab36d80e3061548ecfc1d2bab83876732c56cab598b4d668089ad7411211c57abe0fa9836bd65a95907a0a1f58c9a960d4eaad498ac5c6d1a1fc6e0c0082c6007112a4f8368914530b768a182c8b308900a232eb0486004c2209a4a10021f6d54705d281848b791afc4bb6526ce2092d441a400542c0350a89069f42a0832492c03878090abe0ae3b1c8e02640074a1681d2da74e41259c613e263788c3e523a9884c061499800b04da20e060250e8582a1288010038c2e97c1f350457acb349acf5291601c62704e0645e696090c009a4c220d84d104b18e9c0c9f82899371f5922c03a9a3a2f3480134883d1346020949a4980c1701c9e5e169b84805189b5312a11968d81114018f635348c84e2c0446042500d01056640f960f013,
  0x11c02484a51dd00ba9528034aa8b243cd1d3346d08c6b022a3d6c1e5d8ad46280300006201902172d21a9e1101645d0ca6540b91438041e9fc3e5802890b29c00218f2711b0681d420ba46660047230e26229110780e014cc9e18019828415238e0123ba017548005d2891a58220f02c0e025087a12011681c111c95d423a04a78343999a867e640825dac67561854c594e28c50bb15818000512001228e38988a4441e03805330819666635680c4c9e0d2867e976b19d58900ba3684a3a0a3d4a612790c9818018548e38048ee805d4a915125006aeda6554d01448594e0011671290f02c0ea1838aea12da813c1a4205542d841a112930203f02a4740a0000a246980b039a105d1aaa48a38c4102402ccab123a41701e5b8a4040033abc0e28002e9468e22012821746aa9228e31040900b32ac48e905c0796e2901000ceaf038a1441a50cfd1ea54bb408685420553ea140a78ac0e2d8f4240241a042239002e8b858220ec2c0e025003cb7582e52062081181667561251c900ba35a8920c255b0655700174a14b238893f018649e15251801e3e0517d4a41438011e5c210594a6c1701cd523169a0122f001f496309f480ea62169a0122f1342c940c27c7c525a058d94ec907905781f5fb318243002c8fa6e2608e7a194db6d3a6759074540658b084e623a04cf2f02ba85326e4f06858075089cee7e179c808001d0254d34038947b3a390496afa3eb30e2c035ae82242002fd74a451220dc381b0c0501c014f18a7a9ca60329b6da74ceb20e8a80cb16109cc474099e5e0773f0e8123d9d2d5f47d661ad7411212f83e3178af57ea55e15d36c12180174a2441bc98381b0a0393b0ca74ce99628a80c7a9c89cc47409a6db67761ac83ab11f03804793f84c74005a290f83d180a0213a652a0367e0a29e620052268f87a184e436a96529ce47e7d0b80e2d35824646808a75b86d5c0016aa4441a86c30143e95e6608289066555a3a6e4342a102a834f9601c5b1e84804814003c70635815d3611212f83ebd5fb0486005d2dd106f2a0e43938521701e6127a302e9147120165f4b11dde5206944a61a0207c8c180185e2045478548e005d2dd1c882a0e43937358b2346808930186d1a13e6a0c0082c5a280312cb8272c9ad7471600dcf8091a8acce9c0ca658a7a0a1fd947d660017ea94d08405360a1f5987f652f83ea80daf57ea55e1b824739a29e627b1a82002313503462c1218013470278d814029a820667a1a885481b0200152be0389400a6398d805347fa45bc41422082a85501681c5750a7834a31401800594e014481523a0500a1572e5620038994c0521c80a66194eb1d326e3f05058073eb245e720029d347a184c4680c009b022091a9a4d67a0a0b2387f63a70329996a6db66b5baca6478099dcae1c0207c8c180185e208f5599020635819d5eb60f28834b9152844e040001c4a72091f592715ea9836a998a94f403100c810353a82c6015239d4fa6f4da7d421b2809cb2373caeda68a0b21cbe004415c9a3910cb14c900b982588d8817c9c41258548e454780174b747220721788044d6ba368d17c1f060057acb048d4f4143fb1d38194cb68d2b64d999601d,
  0x15bc41201747a0cc6ad21a153c1a4205542a241a7cb00e2d8f4240240a001e381c4ecae9b37049762b518a0e625028849a75449e0008c380d86a280e05c200788034aa9a2995114160e0110e5f0d9400088280843d477b2de1e64081251c6756001449131140640487c116147368d01801169a0123525030f53927cd4facc38b017c1f5eafc062337524162d18bc536db6090c00b352220983b1b0a6080d29a58aa8b2f03c900b2ea908a8c4605d22ac33040c6ad23bbd1e8332bd93c1a5d8ad4628030000a211a39942a22c038c24f21930b63d0c00c24f90a91c71470b920ee7e41a04ae9b048d532c53d4e4facc18bc45a6828a616ed143059166112014425c250309f3538b017c1f5eafc0623058b4465a6090c00b052269106f260ec6c29a385d22a646a311ea53003c894021a14ba4d42054292240a78be960e950ac0e2950ce8132d8f47a3a2ca70f34209008e012028841e4139af868085e07d501b1988176d35fb314f310152514163e4e50e5f0d940f635100141001129781a31270309748088e42e483b9f9068118bc536db058b4465a6090c00b352220dc4c1d8d853490ba454c8d4623d4a60079128043429749a840a85244814f17d2c1d2a1581c52a19d0265b1e8f47479a1048040f20aec56bc0f81800bf601653805121c26a111c85c90773f20d02c121801348b4313c76360d02805492d8900a2a92084b800599b89622a40a00c00513b80a215db9068e6169a132c5048d4940c3d4e49f353eb30e2c05f07d7abf2ba6c062318bc4162d119698243002c1489a3b1bc98381b0a68e1f5e9057eba07008d4fa099018243002d548881b0c05010a304cf2f03ab08ee7e5807474095a9007b4409008223c2c0381e412ba85781f4f0697f3c51abccc1032aad1d451cb5cc6b05b07976d32aa691416449803a5114998b69d439dd42275c8a808000188064081a9ed4c1b54af80e256090c00b25226ce66e1b0c047456ca8834968c27d42814f1581c591e042883c048ee7c29331151e396bad83cb9152eda6554d2282c873ba24c01d28a844e040000c4032040d4f6a60daa57c071296d3a0059291368e398d86023a287d7eba5e904d4fa07009693a14998fac6098e982430029136881e8d86010a207d7a415fae81c02353e826405a07562c23a04cf2580f3a0ee7e088e58243002e964a447220883b1c0d860280e4f816497411dde512986808005d2391076220e03c1c7402c92e823bbca2530d0103e5847aacf01332040ee7e33abc7409514f072d731ac08a8f5b07976d32aa691416449803a5111015722a5089c4259020004c06439dc072b148b464081297814011a9ec9c0c068d07a3a5306c972536044240254af8b69d03894eac234ad81e3e39049601d38b00d6ba089096adc1599d7c1f4e0657acb4cb1412353d4e4fb3e18bc58243002c9489a371306d2b0aa0d3e856b9601c5750a7834a35799820956a995568e9ba0500635800174b750220b4541c871ae6e4c06458f24eb70dab85a07562c23a04cf3424397c36503b98c40051447c4a5e27030973e11cf4e01207904e6be5e07d501b5fb314ec9058d862f16090c00b252268fa6e260da7c030a91c324c,
  0x14f27d421b2b0e4fa003a95c9e35a71183d500c00ca2950a93400882e8903416a9134b8960a00caa550c9183d5028a24894f028851278002e93c96470d4481a0b5440a23288868e1c0200110501207835500d2867ea3a0801749e4b2388804a7869433f51d051ea52ea548a894bb4086852803508152995106810b920394c1d0247a3a09008223f5953576d32aa6914164397c4005119680a21269d51278078ecde9b40a793ea11c9f562c21297800752b93c6a29a73c8dab8169c5681d524ac6e76058b53666002c9606e27930534d0d2867ea3a09152c8f52a5da04342a102a5d26a0d021724052443a04a053c9f508e4fa554d2eda600459d4ae3c0e012980f30a98be964805ca40d46a30a28900238b85422a58ca98608980c292d0880a252f138184ba5084a01a020acc81f2c1e0264d3aa9cf67b658017a763a1b86a1ca5c816724169a0122f002f54c743712c554a099e5e077318a27675821ba541d7b934ea371128c50005d220ac381a81e930459074513b1d02562c21c9f49a75449e06e22518a1762b0ebdd4abc1e8e96a400900822425f07d7abf374a81eee6090c00752b0d40f047b2dd1e64081101667561251c900ba365e8f4190d0a4777a102a5129a0500152386808387807cb00510a24f0bb15875ee834f98d5a9e0d28544580716c7a120104484be0faf57e6e9503ddca31430486003c9d8ac3503bc01e5f4b1849e520686006554585c964805900145d52115183f430011a5023108292f9508692778bacc7e100104c7abc0f9681cbf601653870091cc4a0f773048600371586a07950cc1401350441a2e36ae054ec5a0756317169a0122f250309f1f1498c9a75539ecd2b9002f56477370d41d179512e4a996d0a25eb00e8e1e0b5621e026759b134ea893c29cf6a3142ec561d7b9a5727b65af03ebf602cc7e100104c7a5a071653870091cc4a0f7730486003b1b8ac351001e550e27c7c163314968d41111014dab812949681d0f01162c20d95800b2531d8ea6e34080380e9b1f470f73a4816ed128a605a68048bd0c16250311661279783e52120144349598fc2002098f5781f2d0397ec02ca70e01237cd8ee57119440a21269d51278539ece625518a01eee6090c00561a8740ef79b00c4600379586a1d03cd9706c792d03a2d38ac584a4959d0269b3302c5a79a10a23e70091bd7ebc0fafc84b31fa9cf637111cc4a1b2821cbe4e0612cb84d3ab0486003b0d442110701e92133ab08f26458074540659b6c52664d4d84e59100144b492c0396a402d8f42402089097c1f5406d7abf52af14e7b07bb846513b95d8243001bcac350e81c053641a382e432623518180191016152392516387b9501a4777a461eb76894530333a2182c4a0622cc24f2f07ca40510934ea893c2ec56172294ca8772ba0d3e6356a7834a15128c50002c9586a250e81e92051194443360e4ed36db148b5641d050056ab8129781a31360449c0c349ac9668163b932c5048d4f4143fb29501b52af0062337048facc38b00d6ba5f07d7a41588f87238269d51278539ec6e223989546285d8ad8243001586a0f03bb804111f84c74b28b0f23200441d038140700e321032bd8ceac,
  0x147aacc9572c038b63d09009028023bbc1eee1c525762b518a00c002ba6c062337048e2c008908e6be5f07d501b5eb2d4ac83d30532652894c2a44130183404539ec0a21149683a511a02044051b9d84a5e2747456640f96000883c92864208e8653a704cb68612958075366659adc500635474f635138b010fb2603056645ab1000883c93894208e8653a704cb68612958075366659adc500635474f635138b010fb10c14980c279d86d415ab105664219303e463c04c30033b95c46510b914391925c993e26198800400028a9701e5bcd4df58078e02a473a9f400ba441587206a0c754f31189b536663604450063d8d4d232138b0008835134542004c75445807280345b4ea8e82720923d4a45449c6845da91428e872f86ca02002894bc4e06134ea3404001749e441e4dc56251086c32110782c0e025058e7e0a270327b1aa665a08ab130186b5b93e6ab29926ccc0b168a00c2b3209cb278098800a772b88ca27d64871ae4b3a29a685b4e8c810720915534373c894c2a1139c4483510a282c040021da203149d4fa6fac00174b7440e40d35368c2726c089ec6a6919022ac9b330a00c2b3209cb278098800a772b88ca24b3a07270320415534373c894c28a0b21da2b60f1f5986b5d2e4543510af83e04002f57ea55e00c46753e8017488378e40d585619820900b98d5a8f41a78348d9790d0a840aa8544834f801448032164ac5023052ae6b16468d01126030da34278c418014d998162d001f0d44a14822ac0c279d89a691b0205c07199e85a71524e536db590756ab8189b4d8113d8d4d23235ae8facc002fd604a1a0268d394d9bcf6c51701d30e0169ac123211980d01144518dab85a4e90e7718bc464085d8ac6e22030014abc0188cdc1239a74b40e2ca8941561c8e0ae3b588f8224235ae8e2c03eb317c1f5e904009e471307a34140901e0478a3089414605d769148a3890e22890d12600e944440510970940c279d86c08198800400038a1441a002813c8e2b1307a3412012ac0d29950aa550e5503d502890d1ed54a0612ed949b39441a4005542a241a7cb00e2da74e4124f898de23010000eee449e00a212b8ecd6ba38b017c1f5e904365600210ea351203ea0d345059754143a608a890028d1c8828810861f6090c00be5e07e8245462ed228c0b921c4916f28834a1511601c5b4e9c8249f131bc46020001ddc571d83804716004484be0faf6aa854104c743c04904963b2405aa805108e4fab16111d145206954aa1ea806cac893c3048600471d4d4501a890395407165445b4ea8034720927c4c6f1180800077715c760e011c58011212f83ebdaa84c743c048eea8a3a0aed2248059152c5da901442893c06cac393eac584c1218011c75351508c351205aa81d5aae1663f36044200234ae41e41002f5606a0955580be0f9c024bd209cd3a0ea01681c5951280349f131bc46020001e0857a981442c12180174a23a970883b1a85aa8a250068b1404fa841e3b002e9445c2b91076160254d1446059481a454b154aa1ea814530860b22da64948aeaa28f52976a4976810d0a840aa0d0217240e8123d1d04804111faca3e29a7094bc893c29cf60f1d9bd3681,
  0x13b04c24023ab081e3e580747b3a5cb48a6995aae110ef36044d26b1601d66db179bd352e4e99cf264150184e590d940400511cbc22425f07d7abf2ba6c522d358ccfa36529e84a5e189a89c0c259d09a30001bc660b77d040e281c02544ef1d9f83a573b04ceac2580747b3a5db4d6afa45058d633439dc6e762ba6c22425f07d7abf3c99166db4d4b93a67150184e5910014472f12978522d189a89c0c259d09a30529e8fa3600220de3305bbd8a980c9ea720052271347c184b82e8d432451c3e0523d06480590d0a4544a102a5077a0d3e47480145441259601cb80f058065b972de7081400548e389d8a45a03100dcec574d95534bb69a282c873b8648c1e0206ca0200288e5e252f138184b3a134600051220de330e02dde0a1fa18824b4605c2c0348a38324647a0c900b0f010868522a24365342054a0ef41a7cb00e2dcb902800a91c713b518a00c0023a400a2a5c0796f2f5db4caa9a4505912600e944522d018810e771b9d89c0c259d09a302ba6c006f1988c172f33a70322a032658a27311ea727409a6db6792c2ca7c1e7423d56640819d5e773f28a763a048e67063581151e1d2895534bb69a282c873b8f674b57d224c06b198dcec7d1b294f411212f83ebd5f8c4d44e0612ce84d180a45a005b9bc662305cbdec64abade7081400e276a31401800477795d36005d220de592a1409836140702804013bc6a7a9c82246318c9f5986b5d2f83ebd5f9ba522b32294f4004d1e49436198901529091ce6871a129e621b280c4e02002a70327b6588cba996d03c7cbc0f93256b00eafd74b35b9aa52b56200c40873ba94f4004d1e4dc4a1b0cc480a9487d7a415fb301d420d940e01210014e73411968f93953cc450063d8d44e2c0448c6319159900620439dd4a7a00268f26e351286c331202a526b16468d01126030da34278c4fb2306004009a35128140891b24f91b048c94c1b4c064d011549cd3a70369b400a44d1a8622a8cc3d6724159916ac4001e4e86e25c4248b28792a3a2127a5da04342a102a9f50a053c6f4d87cb02b322d5880044208f2742b8c82c4f92ac03a005a2c8e86e25c3ea28f528d010bb699752a373b094bc8a0b1428e4e82a1cbe1b280013c964410864210f0589ed84a4c1401a4605d464348a391ea52402cba9522a24a14710474c24f219303e463c04c30033b95c2e450e4649726010008e90028a9701e4fa856f352b5040ef73a9f42a47078e000ba440e4644c8bacd86767baf03ebf601c0246f4d959e034041cc4a371103c70753e80110391901dee5f43058411d45d0c974a299502e451e9fc56640e52cf013078e14e7b1a0206e225e07d7ec038048de9b2b3c0ea7d3989400883b0e464077bbc0f0133b98c50ee3d050facc3fb297c1f5406d7abf52af0dd2a0ebdd4e7b1a0206e2200220e8561901de0861f02919102092c2c030c9183c040d94ca10f47a0cc6ad21a153c1a4205542a241a7cb00e2d8f4240240a002a4707bb871495d8ad462803000ae9b0188cdc1238b00224239af97c1f5406d7acb52b200a21539ec680800220f636190a038ee0ba461e8d9791dde005d2891c883114084320a0121e9a45058a93743b456cf6,
  0x12d4bc24ef359b0de231701c0400169b80f044c304af4e189a8f6352742c100105bb8525a0e9440a21449e14e7b1398962c2068b84a5b00288ea361a8ac465aaa23d4a514c10d0a860b2102a8ba62053c56979749a834085c9014910e8125b1e8f47412779bd78a40daa5947e0a1eddc336b9f46c6b1981442893c29cf6393eac5841d288a4b400511d46c351208c16ee132783402002854407951601c0510801446e2d1586b2f0aa059c8542a48304252a55aa8e7d25db20051a210475351706a240e05a5d542890c0a210028d1c883a9a86a240e3eaa85121a3d4a5d2685c90a20d052443a04a85449f1310d0a3d411601c029a16d3a84a815c76720903804716004484be0faf6aa05108e4fa00582991075371a86c351207024ef461129e8c0baed229147121c45121a3daa940c25db2936728834800aa8544834fa150458070f0129f1315c76391c00a685b4e83804720904c80716004484b40eaf83eb3618ecfcbd5c9d82668749e4c800582991074370d8561c04011d207179c85a685306c940c549f09e76002909837183a020655599d5e8e7428a78396b98d604547ad83cbb6995534b9152844e8a0b010001f2c224c01d2896d3a07129e02622029c8247531084b271600980cbe0f8accebd65a725c7a9ca6db67761ac9f46f778dcec3135094bc4e06294f4873b92ce803100a45a4d181f46c001982daeab47460c8104bb64ceaf510693ea140a78ac0e2c8f0213a1e02472d731ac08a8f5b07976d34505912fa2a9543c041d9f83a573b04cf264150184e590d941722a5089c40050200047452da740e2539048e2bd5347ceac2078f9601d5aae0d811349ac5807179bd352b148b4d6333e8d80620439dd4a7a12978626a1b9d89c0c259d09a3037bbc00b21982df43c2c420213a098e878091ca191e8d2302c92915d0796eb0313e92ed9514bcba9522a24a00d29a64fa365c8a808000389406201d9f832462a9543c040e95cec133c990540613964eac20d940400511d14e41238af54d1f078f9601d5aae0d811349ac5807179bcd633148b5352b189a86e76529e8deef129789c0c259d09a30002c9123305be90c8f41a5da04342a102a81400e0123d9d20d3e111e1601c5750a78347d1b16d3aa11381000071280c403b3f0648c1e02074ae76099e4c82a0309cb2756106ca0200288e8a72091c57aa68f83c7cb00ead5706c089a4d62c038bcde6b198a45a9a958c4d4373b294f46f77894bc4e0612ce84d1800164a22e0cc172f271781e16839854c43442402e8d6a248309567a082a814f1581c591e0427485410f012394323d56640825db267579f46c5b4e8ecfc1923078081d2b9d82679320a80c272c9d5841b280800a23a29c824715ea9a3e0f1f2c03ab55c1b02269358b00e2f379ac662916a6a5631350dceca53d1bdde252f138184b3a13460005928cc45c1982df41541b3d0a854a060840a49b507e864605d22a63003cbe4e2092c2c0340a002a47002591c5c1c8610cb05b078c4105da44ceaf2402d448332aac8e8d4705d1a8648a987c0a3003c86852f938824b2ea548a89420542c032803502800a91caa550c919069f1c0243c042c038767e0e95cb63d,
  0x10e95cec133c96962da4d9bd30bb1701c6e76189a89c0c269d512783a828d6ba169c4fc143db21481b54af94e7b3eb3144ee41a7cb00e2da74e41238b00de23010000e4a0288400bf2b1286ae90aa059c8542a48304252a55aa1722a38865d4a8700850a386ca0208e87cb0893c0cc40020001c940510a5db20051a08f24a1a9686a7a0a020027d661fd940b6baf83ea80d8c9e0bd5fa9578574d9b8b40d18938184b25134ea893c29cf675050006a07250591743439dca6540b9147a7f19168394b3c04ceee55e07d7ec0078ece0122b4a912783a828e625001b86a072d45d66c3002f4ee6e1a839ca8922500bb520d94074092851c2e45104747a7f0f960394b3c04c0a213a829762b129789c0c259289a75078ecad2a2ca71781f5fb00e0123989472f7449e00076370d464072d45d66c35e07cec135fb00f31038048de9b078ecacf0199d112783a828e6250012c6a07250756a4059c90240a199d0940c27d38de9b15968ad495d8ad46281b8880c000192962c21c9f40a21269d51278001d46a0a1d0f01212778ec901d22859ca6b360b80e2d38a9036a95f1c824714e1601c5b51a89dc57a70dcec3135094bc4e0612c946f118cc404d3aa24f0a73d8e4fab161000ea35019282a81672150a920c1094a956aa3aa2bb69a282c872f8800a23288725c5da9224f01b2b27c4c252f25db2834f9acd82e038b4e2a40daa57c72091c538580716d46a27715e9c6f11a9cf63135138184b250cc404d3a800ea350b00dcaf52ca89029e078ec6c5a50068acee51cb8bb520e9444a5b11520552435add06810b921641d1d0256a401e8e8240a449e036561c9f562c23788d3e26001d496351900c9494570709ce556ad0b23c08008d55507905781f5f8284e6258b095692001d4dc4b1a8c8240a051050e3f25239f4149110d0a3d41074a284a80880a252d8a80c2916828020d1b9f8287b6429036a2772a57c571d9c8240e011f59871601ad741121224f0a73d89cc40917884b8005f9d4dc4b1a848141f5f9097ae50800826f558b084e6228a60e926198810c16250300400459e49e76038880a21269d5127800200dc581b8d41cf58b9d9ca05108245e2d34128184d3aacc7e10010017ab0371609c3519098240e72a951d542ed4886850e9444a5b42054454815490d6b741a042e485907474095a9007a3a449e036561c9f562c200200ea6e2812c6a137ab94470b4d41816333555400bd581d8b04e190b04c1204011ca552a0343cf529950727d28a6039363a4990c1610c14940c459e49e761b3b8ef17598fc200234ae41e415e07d7ec032bd8e0125b8a4662039a74263d01000b52f03ca80a21269d51278539ec00a2371586aeea121cbe1b280823a4b931e0267577224f0331000800079501442778bacc7e100104c7a0f20af03ebf601c024734e96a5e00511b8ac361abba004fa6a6ccc0b198a00c6aaa8acb4b16109cc41b2b134ea331000800079501442594e2cc7e100103c82bc0fafd8070091cd3a131e96a5e00511d4dc561b0d5dd1f14d35663f080081f5042a80263d2d4bcde23010000f042bd389c0c259704005119684a5b028849a75539ed62c200288ea361a8acb43d,
  0x1001dce86e2b0dc104c390ba3ca6902c1d82931acd86005e9dce82c15080107b0faf596bf5d1e8286a089fc6e6d1a030027d6482c60a60d93018a5389a4d64b3413ceca93e0006e2d041e1967a0a2f03e7d64afd74a60d9a822a5389fc6e6d1a0b23c0c008bcd20b181a56c4c062c03a4b87ad480120103c7038048f498111e1601c5b4e9c824712782458260306808a93e01c444f2f0acb61f290d8102402adda2514c0ccee212f88cc08825074ae29318ecfcb3618d41400439dce86e2b1d6402d38af03ea40dafd80a75e80164a83a1c4104f672489e800aa8544834fa1504005b164ac501e8703606262acc8104738cceb224a45741e5c8a8080031ab406264f168a40d2a9544a520f010364f2693126ce4005542a241a7d0a822c03878092da747238390481c023eb30e2c0089097c1f099017b155bb44a2985a43d63254305966c31d9f852630e95d16793b04c6c0803bc0f31055a486674169a0425c048bc944a1a82800883a1b8ac4a0f2ed22b915121c40478a3daa940c25db2a20d0d414005b2813c922b140983d14090380f2d2c4c8105c078c6aa5da451817243891ed54a0612ed933abd441a4f898044f48b78824b0b00c2a440c9250a82002d940922b1407a1c0d8189e2a5c4440800002d8ac3d0e06c0c0227c457314018993c1a51b652c184ab551c1746bf122de2092c2c030d010c2a90abe03e525707048054d4695a9311974324942a0800b655281247c2b1347a2c100702408260184e2c1596c10fb12014425f4305916791b130465d260309e4a1d9f852633b04cf22100220e86e2b128941f5fd197a41588f81c02098e8223c1e024b00e1cd04b69d03894e41238af54c1b54b28fc143eb19344c4e99d76d33d8d454064505810dd139654a7a439dc411219020980c1a8280088371589c4a1d0d8504c96a6032004e269104d109325a980c932569b25080869d338a80c2716020020b6ba94f432040dcec0d188a4c6b3618d41400441dcdc562792a88111e0f01258070e6825b4e81c4a72091c57aa660a64dc2c038bcde29318ecfc3135294f4bb69a282c873b9ec6a080082dae32040dcec0d188d414004da20ee6e2b13c941b53af552ca38048fc1439d14fb3d4d4ac440526c484a5e189a94a7a3d8d4100105b5c64081b9d81a311a82800b2441b89e20218c49cfb060044259048b04c061499935291b9e44a614505816d7439dc64211599000883c9284305279d8411d1b0206a0a00220f24a19085dc5727a8cb483408e81239262eda68a0b21cbe17228823a3d3f87296780992e4c777283c82bc0fafc866f118cc40020001c947505224f005108006a0a048ed0239262089ebb6985c8a8a0b07008872f86ca0208e87cb078099dd86b2942c5b4985d8c4d43d1d13818120112e4c0f1d958867e0a1ed90a40daa57c72091f5987160044844d3aa24f0a73d9d41433101bc46020001c9405108017e3521a30894f4605d769148a3890e22890d1ed54a06126ce400550a821e024767e0e95c72383b04c1d263cb3494e950a89069f4bb64b00e513b912783a8293e262da74e41238b00de23010000e4a0288400bf2b0d48611348c8dab8043a5681d153d166c3,
  0x10782c08c14892016baa79152c004f2591c5c2a11808bb672002a922d21504834fa8544005b278b256281307a28120701e5a17820024a3a8017e9a06029411a169a0122f251d4facc5f07d7a4c058c0009a371589a4c8313cd4333d29036a75e8144870091cd3a5a0716478100104c80b40e8b4dcb35ba60326a08a74e06d368c12ea9259ed96695c83c82b1611d0940b180bcd2005ea68dc56269316e6aaaac83a131ead5b85a0727032594e264dc70090b00e735f0c4e6b1611d094005eaa5346e2b0b8970248bf449290188064081b9f15097189c082844e06504154da3132da51a8d0aa040a002a473db2d601d2d03870095e07d663f2c8f076395f9ec204c179a41630260309ea925c416ac41e9fc56643c04cee4b5cb484660441286a0a001d0dc562519935291401816d7139646408100146e761297856641a82800792792844a90eac5b4b35ba60326a08a74e06d368c12e9b461ed96695caf03ebf3daa57c72091c538580716c7a120103c982f3482c602b322d5884b881e0267725800e86e2b134204c0da94e2a7988b00e0054268f4301725c020d1b824587e0a0980c7d630a4cc004d9e8540a460d0d81106004d2b6048b1601d1301966db14999347535ae800bf5a128540a3d8653ac74cb68fc1458518f6350448cd6ba3eb306a0a002fd344a051d64609a326db66b5baf83eb20eaf482b11f0d414005a1281e0a263fd22d62092d2d3f0b00d41130c92478091ca311ef32894c2a4430a5c928b0d010a8ea0f9484805109644c061599d38194c9b85807179a536c626030c6b022a3cf81427c7d6c1e3db2c1e413fb2862735d8ad781f5406c0c005fb014ebd02890e01251a8ce69d098f4b40e2c9ed4a7a259d00620190206e4c439d566c31d9f852630e95c466029a6572d2441286a0a001dce86e2b12e02a081a05008f7980170a231158a0481c8942812012303ebd65afd747a0a1a8227f1b9b4680c008245826030acb62402884a01a0207cca695b2c03a3804ad4803d1d048040f279f592a69a1c824834f9c538111e08cc0031012ce8a53d02dae32040d41400592250c6e2c958743614070f6652ea548a8928034aa550c918a6995cb48008941158721f32b8176e44cc6c562e169ac180134044134635ae8dab85f07d681d5e905623e1c8e06a0a002c948863e158942207828044f0fafe8cbd20ac47c0e0104c743c048e4ca834f84478580716d3a72091c49e5d4a915125006954aa1923078081b280800a252d8a80c4b1789c58082601c44233014d32b969220941d2b8a4c63b3f0d414003b9d0dc561b93160b60f18820bb4899d5e4805a8906655591d1a8e4325da04342a102a814000170822e15888390c1960e81670f01217272483039431781e976b1854c43442402e8f46a3554460598820675912522956c195ecba0f28034a351adc529f131681c020016538051200170712e158883a0c0189e0b22a3c8e8d5b1311cdf1e02472380700826405a075631e179bd34194ec70facc5f07d7a7b169e142a2088f132652894cb00e24a2c4c060d010b69d2a3a8565b0f948e41212014e24f10b744660441283a571498c767e59b0d0e75038889e76459e5527c,
  0x15089c36500200040052ea9d0e77018804745529c5541c190213497163c95e941b9d8626a12979029e4fa840e25058cd52be1d8e4f6cb36ae1681d598fc5e6c56ad0d5555e07d7e42080081e3b2b1046a0a002c0e66e278489a4e2f03c2d0730a9886884805d1eab32040c6b05b12d1ad4490612acf410550a82002e12c8640198b83d0d131a68a0b2e83c898600170b64b219003d0d12d568e0b990208d6a245106358248304283ad950976c99d5e956785c8aa20d2082a1c9b2844e854129d9204830f01223871f028777626d18393e86cac7f1b8ac5c748a83002333a0b4d0212e0245e4a062053c9f508ec72591e2cc7e695c9ed966aaaaf03ebf21040040f1d9588200581b89c4c09028941f5f9097b5508008264a58c853b1c169a0940c459e49e761b02066d73e8d8d633268c01e3b2b1046a0a002a0dc0b1987976915c8a8900b022ec8a9647a952ed021a148e8a42054a40d41a042e482a95474090f0116ed128a60ba4d1c9f436564305829223a04d12600e944f2641152055243bb0d641d5a9007a3a40a793ea12b10400b0451b89613253049a3005004123234044d6ba5f07d7a4107008223c2c038b69d39048e24c36ae02640068b9681d1501966db14999344b58b084e623a128006e2b104f43286a90362002aa594238582c667e0a13e3e6aaa9ed960f20af03ebf6029d7a594e01448393e9f58c252d8a80c293309cc413202d03ab36da6896b1611d09400389b8ac4c8313cd4333d0b4e2304ba9036a9258bcd80b199aaaa131e9681ca75e9653805121c02473511ed96695c83c82bc0fafd904d262c5847425001346e2b12c10373b0ccf44e06290364b17a9e6208008c4da0d1a1b0226b5bac83ab52002d4412010447858072a57c5b4eac5843505001347a3a9ccd0562603944194cc6d3b1c158b85a68048bc18a0251d416a254af8e4123eb30e2c008908e84a2693000bf4d1b8acc80f2ed22b91512016045d9152c8f63a5db2a20d27c4c17241749a3a04852443d1d048040f6091d145206adda2514c154aa860b078088930074a22202884b84a0622cf24f3b094b636040a80c336b8a45a1b2b09cc4393e81c4a834fa8544580716d3a3505000ea732b130200b5105502ce42a152418212952ad5002591e822e0598eab47258c8102202cceb224a45741e5c8a8080031ab40626002d93e5c2a1180c2626852445c4b0f5c68f55990206356a798e440599d644948ae83cb91501182a1511601c5b4eadda247451481a514c2182c893022cf2552a878081d288880a212e128184f3b0d810336b894b62a030a45a273106cac3505000ea732b1301e0b6085502ce42a152418212952ad5472582e482e93474090a4892ed91e969441a1c9f5069f50a88aa550f0103a510d958a2985bb450c1644980440510970940c279d84a5b15018522d1398916791b02066d71a828009e3a964ac4c2283c16c70aa059c8542a48304252a55aa8e5d85c905d268e81214910f4b4976ca88349f1300800393e81c4a834fa8544580716d3ab76891d14520694530860b224c08b3c954aa1e02074a22202884b84a0613cec36040cdae252d8a80c291689cc41b2b0d414003a9ccac4c,
  0x10182c928e23a292017290351aa428a54b84c47aacc81031ac08a8f2a95432465b0f03c040e95c36503b04d2ed933abc40053ccc9441a11d14fac95c8a942274d4ad4d34020014a7a439dc0620138b06408040046e76189a84a5e068c49c0c2692897254cb68eac258061663f1d8e42002078ed029e4fa84ac4103894163354af86a0a001ccdc120c02472861e93000b84b2390c8033170741a0c1301239430f4985d4a9401a534ca20948f5599020976c99d5ea20d2e454a1138100063581151e0314ad878552a8648c1e02074ae872f86ca076098800a7932094b62a46268922f3488cba814f27d423b1c9ed96bc0fafc84100103c760054260e8572684814062546078095db4c732c45059029e4397c009647220ae4d220e8424a152e03c04002eda6038b2282c891e2cc7e100103c761923154aa1e020016c863a15c381a0901878861c4212ed95106942ae32040c6aa461291e8d2302cceb224a44ba9522a25741e2803572d229a65029e4fa8476392c8f02002078ec00b64495ca81a0c04878861c0252ed61ec292017002d91c8c44a00b83a0d06094701825d3819002a134983d0b8926e1641930194da30565b1201442494ab60caf650069460f5b8a404000286116791b020669411974984a279353adc35555681d4fa840e25058cd52be2c8f1663f3db2d781f5f9082002078ecac411a82800b0399b8241875a220a1b280016cb051250c84e190842449460acb69a848900a2182a25a4b807a5db2814f0ec727b659e588b40eacc7ead5a1aaaabc0fafc84100103c76232ea2cf236040d414005b2c146572713464120503c58088a898c4753e8e01e814f2cc7ebc0fafc84100103c76232e99d5e976c80170b051a28ae4e26848140f160222a26311d4fa3807a5db26757a8834b9152844e814f27d42b31faf03ebf21040040f1d88cba0058228ae4e2684814050c1256e0f46b5124184ab3d041542a0878091d8e4f6cb3cb11681d598fd5ab435555781f5f90800b858259148033138702209044140f460acb69a848900a212fa18d8005c2d960ac4b200f478270f47422090289206138b0565b0445448051498cea5610940eced0d0103e552a034a2952e03cbe4e0e9142d0730a9886884805ca69947aad1016320410ed131ac1663f5e07d7e420c92478091d8e400b7582311480330e044110796c540612014526310940eced0d0103e552a034a2952e03ca68a2f9383a452302c2d0730a98928e21a21201747aacc81031ac08a8f5b1b11ad4490612acf410550a820c92478091c9884e2c040041a374bb64ceaf3f051441a3eb25722a5089d4c1b020014a7a439dc062040a793ea11d8e4f6cb3cb11681d598fd5ab435555781f5f9082002078ec465d002c1505727134661205019288c1596d35091201442500d12c00b85b2c1589643200f478270f4742209028d81e5bac1769131040900b32aac8e8d47218ba9522a24a00d2a954324629a643c04444b03650100144a5b1501852630e95cecf91197400b858258cc57268e44c1231034a69928a2510162202d16d324a45741e5bac0c41032aac8e8d47218aa550c9183c040e95cecf91c0247a4c4bb64ceaf51069722a,
  0x140a793ea12b1056e29010000e2202891112726030962f0d940400511c2c4e2c040041a2e279d86c08199e9481b548614ebd1296c548c4d064f6cb5e07d7ec038048e617058946a0a00288dc6610554d70609901681d588640a242ca71781f5fb016621058945a71279d86c08199e9481b548614ebd38048e6171a828009a37064d24c060b8924b92a65b475611ed96bc0fafd80b31082c4a4f3b0d810333d29036a90c29d7a70091cc2e3505001629a37064881481068089156105081d2b99820820a9d826635821504793fad83c3c0c2e5a4880b22cc21f290906675612c03ab56e0acce9c0ca64dc65570b00ea00d0bcd2232eaec56a31413256060026d8ca53d21cee03101f02832041fd94373e0c4e6814f27d425620814487b65af03ebf601c024730bacc420b128d41400549b8313347a1d1b3020408c2fe48ab0cc100a91cc6b022a3c70095b07876185cb48a699078ed0e775d8accaae4ab61401a518a00c00018800a244fa84ac41120cceac2580756adc1599d38194c9b85807179a4627311974992b529e864085988536c63e050feca3db2d781f5fb00e0123985c6e7c058946a0a002a5126e1e0600c293189cb276098800a799492ce832040d414004d1d06c2a120881433651f828a8199f46c7b65af03ebf601c024730b800dc0b12bcd1d3324a2d1b3031ac08a8f2a034c2fe1c0256c1e2894c2a441d86172d229a6449290d50910213c04cea254ab61401a5d8ad4628030010e770188064081b9f1504c258bc10014fa840a243bb0d36db1e8e82402088fc1e3b2b1041a3436044d6b734ae5781f5fb00e0123985c6a0a002ccdc0a10950a5430e5311416448602e481d024727d078ecac4102890e0123985c0620439dc0075370f066250695516514a921e65ca9a3a9e4547ad83cb96914d329f50a8c50bb158180005121c024730b85c9097682102a8340a053c5620801126e1d808302e060045524048bc944c5905c163354af800733705d189a249ed962f34af03e4c062fcf64f2f0acb6240288c2e4b92a65b475612c03a2101ad4803d1d048300b19aa57c07129588200591ccdc1721938188930134ba00591b894231005c2e8d5523d1a62081188a67592e83cb7148080065570144ea00d28db2916b258063b3f1d826552a9e4b0b91e078081d1c9d584b00eacc98872f92cb81b2803c769f5080168a82b8f0420a0300c10373b0ccf44e06290364d34a9e622e4b8c4da6c089ec6a6919022469b6d9ad6e350500166a825028981a51abd422733040080031ac006295b079764532aac8e8d4700d723c59b0cec133c960aa550c9183c040e8e4ea7d1c0241e3b40a793ea10d9410e5f002d150962b8f0742105018060d29a64a28944058880b45b4c9291002ed0c54231140667562402e8d521710c152380170964720074391086007160100112d2028a800b9591d0380e030f16e6a08ac83a6d36ac5b4304ba60927b659a5722f34af03e9b3313018bf3d8a00c4f548acc878099dcae232889cb24b2e00168a83a0843a0a1c87976d35ba3d14162202d129923a28a40d24a38aa554805c3c0446a90a2950e914b84c0b00c36504397c00b84b23900661d0843014,
  0x107ae428001e83c06b25d05800670b2457416001242e1e5c8516e0a002e82cd14302800b7052610c0a001442a16458291205002181460110140089029444405000741805108604a01000880a641500000790016c54000009402001c8e01c0209901681d59b6d331b4d46422195882012153e8814a173587c6001000a800e75db90060f1686d561c0485408002b8494a175882000981c002429d06128100058821244a04001561c3412810001686cb84a04000421817928100004854540400001721413810000050844e030008013a0c061340c4f0400094080000c1e07038000800741340ca50b8d8020018004f23600801160a3b0d80200278204436008000e07040d41433008006c016b828020019804600a008009a061682802001480cd668088b00e6d1a0bcde0c00a68ea091a92ce87a0a0c8107f650dcf83139aa0066b0faf8307d100d41400050048c1843078085d4a86ca650aba3d06976810d0a655891d20a3142102ab80f01ab081400548e834fade7038049601cbb69955343b3f074ae5b1ea282c3da21d826120122442756103c7c79990a80c873bac28c4b1789c58320402002373b0c4d40d1893838b36d8a4cc9a120bce4a60d95c246e0184432a50b9f440be0c0d4140054028068647a0d2ed021a1546284205432460356102802ea9c3c041c025541c5db4c36501d9f83a5757ad5141610014ec133604512213c9904a5b3ab08d2b641a7c547b58074b00e5a900b63d1e8e824020793d5a9311974980c439dc96741908d66db4d0905e725306cae123700cd61f5f06022193e8814a170183c00a827028382c1349c10011296c1a3715230fc143d895741e5bb450c1610c1512235c8a80800459e40e221b020526659b6d3424179c94c1b3e880060f1a8294a17002a09c320508c04132003c70b40e8e1c8b18f0b4f099628246a110c95c24a50b80c1e005dac8f637170a040258c8c00e2b170b4d00c50128eaa50b9ac3ebe0c001342e05091cc777a266362b172c5c22d340245e0c50128ea9b1188cc02f392983635052942e7d102f83000542246e0a11b9d76e41c8e01c0255acc264034045681d368d1631e169e018011096532c5048d44c063d230562159b6c5266179c94c1b020000e225285cae120183c22193587c00a84da246e0a11995069f1c024b00e1d9f83c042d8f47a3a3b04c3a395aae024023ab08d8110793d0e5f0d9416146348c8962f1001410013c9904a5b068b846602b84822193587cfa205285c060f5f0606a0a002c950891582842cc5f060007d102e97c18001ac3e425f06000110c87d7a18002f830bf3700c00bd0c2f0dc03002942e9b3700c00570908cdc030000c1e033985c006e01b4970034449c4e2c040044a5b068b8548c4d0649e761b020667a5206d521805894f6cb5e07d7ec053af4e0121a82800723700c94996d1d584b00784c80b4018f496976ca884067592e83c814f15882b714808000711014484c0612c5e1b2821cbe200288e162716020020d1713cec36040ccf4a40daa430a75e894b62a46268327b65af03ebf601c024730b82c4a3505001706e0192932da3ab0960eb0990168031ec291aaa310412ad832bd9401a,
  0x8756208598016a010000186760000166002004804005a8042679001d402003b00004110c83c060009008fa3800800ea011c0e002000780c123b008f406001c004040f0184c74110c8007a036ca598ea20d2392c9f131101647451481a552a976a41e0206cac7409a0d02773f05c90a108adc1407039242e510a894028902874187900000760156a78b462081601c655596d468e7128a26b7051442a1d060940229019340c570919c2ca1089242e03]

theorem accepted : checkW (cnfC 3 32 E0) fk 9 words = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27381

open PEqualNP.Outside.L_lib_27381 PEqualNP.Outside.L_lib_27381.Chk in
theorem PEqualNP.Outside.L_lib_27381 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 8), (0, 18), (0, 26), (0, 30), (1, 6), (1, 12), (1, 17), (1, 20), (2, 9), (2, 14), (2, 29), (2, 31), (3, 4), (3, 9), (3, 10), (3, 15), (4, 5), (4, 13), (4, 19), (5, 6), (5, 12), (5, 22), (6, 19), (6, 25), (7, 12), (7, 17), (7, 25), (7, 27), (8, 12), (8, 22), (8, 27), (9, 19), (9, 21), (10, 21), (10, 23), (11, 13), (11, 23), (11, 30), (12, 28), (13, 15), (13, 22), (14, 18), (14, 21), (14, 26), (15, 23), (15, 28), (16, 23), (16, 26), (16, 30), (17, 28), (17, 29), (17, 31), (18, 27), (18, 31), (19, 29), (20, 25), (20, 27), (20, 31), (21, 24), (22, 30), (23, 24), (24, 26), (25, 29)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  exact checkW_sound _ fk 9 words accepted (col_sat 3 32 (by decide) E0 col hcol)
