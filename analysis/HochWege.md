# Die Randrechnung für seltene Misserfolge

Für Jonathan Radeck durch OpenAI Codex am 30.12.2026. **Hilfslemma.** Die Rechnung entwickelt [Linear](Linear.md) §§3,4 und [Hilfssätze](Hilfssaetze.md) §2 weiter. Die Läufe bis zum ersten Misserfolg folgen der Wahl von Liuning Peng, siehe [FourFailures](FourFailures.md). Neu ist hier die Zählung der Ränder an vorgegebenen Beobachtungszeiten.

## 1. Notation

Zwei unabhängige Bernoulli-Stapel haben Beta-Prioren mit Massen $S_0,T_0\in[L/2,2L]$ und anfänglichen Misserfolgswahrscheinlichkeiten $q$ bzw. $q_B$ mit $0<q\le1/4$, $q/2\le q_B\le 2q$. Setze $p=1-q$, $P=\sqrt p$, $A=qL$, $M=qN$ für einen Horizont $N\ge1$ und nehme

$$
                 M+1\le u A
$$

mit kleinem $u>0$ an. Alle Konstanten sind unabhängig von $q$. $u$ kann bei der späteren Anwendung durch ein festes Vielfaches von $n/L$ ersetzt werden. Die Posteriorhöhen nach $i,j$ Beobachtungen auf den jeweiligen Armen seien

$$
 \begin{aligned}
   U_i&=\frac L P(p_{A,i}-p)=\frac L{S_0+i}X_i,
                 & X_i&=\frac{q i-F_i}P,\\
   V_j&=\frac L P(p_{B,j}-p)=V_0+\frac L{T_0+j}Y_j,
                 & Y_j&=\frac{q_B j-G_j}P .
 \end{aligned}
$$

$p_{A,i},p_{B,j}$ sind die Posteriormittel, $F_i,G_j$ die bisherigen Misserfolgszahlen. Für $i+j\le N$ bezeichnen

$$
        a=qi,\quad b=qj,\quad k=a+b,\quad H=1+M-k
$$

die mit der anfänglichen Misserfolgswahrscheinlichkeit des ersten Stapels skalierten Zeiten. Die Buchstaben $a,b$ zählen hier weder die Erfolge noch die Misserfolge.

Betrachte eine Vergleichsgröße $Z_{ij}=U_i-V_j+c_{ij}$ mit $|Z_{00}|\le C_0$, wobei $c$ von den Zeiten und den bisherigen Misserfolgszahlen abhängen darf. Im folgenden Bereich gelte

$$
 F_i+G_j\le\eta A+2,\qquad
 |c_{ij}|\le C_0 u\sqrt H,\qquad
       |\partial_{U_i}c_{ij}|+|\partial_{V_j}c_{ij}|
                     \le C_0 u\sqrt H/A.                             \tag{1}
$$

Die Ableitung bezieht sich auf eine glatte Fortsetzung bei festen Zeiten zwischen den jeweils möglichen Höhen in diesem Bereich. $\eta>0$ ist eine hinreichend kleine feste Zahl. Bei jeder Einzelbeobachtung gelte ferner

$$
  |\Delta c|\le C_0u\left(
       q/\sqrt{H_{\rm vor}}
       +\sqrt{H_{\rm vor}}\,\mathbf1_{\rm Misserfolg}/A\right).      \tag{2}
$$

Wir setzen in (1), (2) bei Bedarf einen festen größeren Wert von $C_0$ ein, der unabhängig von der Wahl kleinerer $u,\eta$ ist.

## 2. Zwei Gitter

Wir verwenden entweder jede Beobachtungszeit beider Stapel oder auf jedem Stapel nur null und die Zeiten, zu denen ein Misserfolg eingetreten ist. Im zweiten Fall sprechen wir vom Laufgitter. Ein Gitterpunkt ist durch die beiden Präfixzeiten $i,j$ bezeichnet. Auf dem Laufgitter ist zusätzlich seine Lage durch die beiden Laufzahlen eindeutig bestimmt, da jeder vollständige Lauf mit einem Misserfolg endet. Die zeitliche Begrenzung ist stets $i+j\le N$. Wir betrachten nur Punkte mit $F_i+G_j\le\eta A$ und nennen diese Punkte zulässig.

Die Gewichte $w_{00}=1$ entstehen wie in Hilfssätze §2 durch

$$
         w_{ij}=\pi_{ij}w_{i^-,j}+(1-\pi_{ij})w_{i,j^-},
$$

wobei $i^-,j^-$ die unmittelbar vorherigen Gitterzeiten auf dem betreffenden Stapel sind. Fehlende Vorgänger tragen null bei, ebenso Punkte außerhalb des gewählten Gitters. $0\le \pi\le1$ erfülle

$$
       \pi_{ij}>0\ \Longrightarrow\ Z_{ij}\ge-C_1\rho,\qquad
       \pi_{ij}<1\ \Longrightarrow\ Z_{ij}\le C_1\rho                \tag{3}
$$

mit kleinem festem $\rho>0$ und festem $C_1$. Der zulässige Bereich ist bei Rückverfolgung abgeschlossen. Wir können bei festen Stapeln in späteren Bereichen beliebige Entscheidungen ergänzen und auf dem vollständigen Rechteck der beiden Zähler die Intervallrechnung Hilfssätze §2 ausführen. Alle Ränder, die einen zulässigen Kandidaten betreffen, benutzen dabei für ihre nötigen Tests nur Punkte im zulässigen Bereich. In der Tat liegen die zugehörigen Randvorgänger koordinatenweise unterhalb des Kandidaten, und alle betrachteten Tests des jeweils nächsten gegnerischen Zugs liegen höchstens beim gegnerischen Zähler des Kandidaten. Der Fall nichtbinärer $\pi$ folgt wiederum durch bedingte Mittelung binärer Entscheidungen.

Setze $\omega_i=1$ auf dem Einzelgitter und $\omega_0=1$, $\omega_i=q$ für $i>0$ auf dem Laufgitter. Für feste Zeiten und jedes Intervall $I$ gilt auf beiden Gittern

$$
  \mathbb E\left[w_{ij}
       \left(1+\frac{|U_i|}{\sqrt{1+k}}\right)
                           \mathbf1_{\{Z_{ij}\in I\}}\right]
 \le \frac{C\omega_i\omega_j}{\sqrt{(1+a)(1+b)}}
          \min\left(1,\frac{1+|I|}{\sqrt{1+k}}\right).              \tag{4}
$$

Links werden nur zulässige Punkte gezählt. Auf dem Laufgitter gilt außerdem für $1\le K\le M$ und jedes feste $D_0>0$

$$
 \sum_{K\le q(i+j)\le M}
    \mathbb E\left[
      |w_{i^-,j}-w_{i,j^-}|\mathbf1_{\{|Z_{ij}|\le D_0\}}
          \mathbf1_{\{(i,j)\text{ zulässiger Laufpunkt}\}}\right]
     \le C\big((K+1)^{-1/4}\log^2(K+2)+\sqrt u\big).                \tag{5}
$$

Schließlich ist die Wahrscheinlichkeit, dass auf den beiden Stapeln bis zur Länge $N$ die Misserfolgszahl $\eta A$ überschritten wird, höchstens $C e^{-c A}$. Hier und unten wird zuerst $\eta$ fest und genügend klein gewählt, danach die obere Schranke für $u$.

## 3. Notwendige Bedingungen

Wie in Linear §3.1 teilen wir die Stapel nach ihrer Maximalhöhe bis zu den festen Zeiten ein. Bezeichne mit $R_i$ die kleinste ganze Zahl mindestens eins mit $\max_{l\le i}|X_l|\le R_i\sqrt{1+a}$ und mit $R_j'$ die entsprechende Zahl für $Y$ mit dem Nenner $\sqrt{1+b}$. Setze bei festgehaltenen Zahlen $r=R_i$, $r'=R_j'$ auf dem ersten Stapel

$$
 \begin{aligned}
  W_l^+&=X_l+C_2\left(
       \frac{r\sqrt{1+a}}L\,l
          +u q\sum_{\nu=1}^l(H+a-q\nu)^{-1/2}\right),\\
  W_l^-&=X_{i-l}-X_i+C_2\left(
       \frac{r\sqrt{1+a}}L\,l
          +u q\sum_{\nu=1}^l(H+q(\nu-1))^{-1/2}\right).
 \end{aligned}                                                       \tag{6}
$$

$0\le l\le i$, auf dem anderen Stapel gilt die entsprechende Definition für $Y$ mit $j,b,r'$. Die zusätzlichen Schritte sind höchstens $C(\eta+u)q$, denn $r\sqrt{1+a}\le C((u+\eta)A+1)$ auf den betrachteten Stapeln. Sie können damit kleiner als $q/8$ gemacht werden. Die Größen $H,a,b$ beziehen sich hier auf den Endpunkt selbst, in der Randschätzung also auf den Kandidaten.

Für eine Folge $W$ ab null, gelesen an den jeweils angegebenen Prüfzeiten einschließlich null, bezeichne $E(W)$ dieselbe Bedingung wie in Linear §3.1. Nach dem ersten strikten Unterschreiten einer festen Grenze $-D_1$ beträgt jede weitere Abnahme des laufenden Minimums höchstens $C_3\rho$. Die Aussage ist auch erfüllt, wenn kein Unterschreiten vorliegt. $D_1,C_2,C_3$ sind genügend große feste Konstanten.

**Vorwärts.** Jeder aktive Punkt erfordert $E(W^+)$ auf beiden Stapeln, gelesen an allen Beobachtungszeiten. Dazu verwende einen Weg durch tatsächlich ausgewählte Vorgänger. Im Laufgitter werden zunächst nur die Enden der einzelnen Läufe betrachtet. Wie in der Blockrechnung von Hilfssätze §2 ist in einem Block auf dem ersten Arm von Zähler $d$ bis zu einem erreichten Zähler $e$ für den festen zweiten Zähler $j_0$ nötig

$$
     U_e-U_d\ge -2C_1\rho
                       -|c_{e,j_0}-c_{d,j_0}| .
$$

Anstelle von $2C_1\rho$ genügt eine feste Konstante beim allerersten Block ab dem Start. Die Zusatzkosten in (2) durch die Misserfolge auf dem Abschnitt werden so behandelt. Es gilt $F_e-F_d=q(e-d)-P(X_e-X_d)$. Der Anteil aus $q(e-d)$ kann in den ersten Summanden von (2) aufgenommen werden, da $(1+M)/A\le u$. Es bleibt also

$$
 |c_{e,j_0}-c_{d,j_0}|\le
  Cuq\sum_{\nu=d+1}^e(H+a-q\nu)^{-1/2}
                  +Cu\frac{\sqrt{1+M}}A|X_e-X_d| .                 \tag{7}
$$

Mit der exakten Höhenformel in §1 ist
$X_e-X_d=((S_0+e)/L)(U_e-U_d)+O(r\sqrt{1+a}(e-d)/L)$.
Bei negativem $X_e-X_d$ kann der letzte Fehler in (7) durch Absorption auf der linken Seite entfernt werden. Bei nichtnegativer Differenz ist die gesuchte Schranke schon erfüllt. Das gibt $W_e^+\ge W_d^+-C_3\rho$, mit der genannten Ausnahme. Zwischen den Laufenden wächst $W^+$ während aller Erfolge. Damit gilt die notwendige Bedingung tatsächlich an allen Beobachtungszeiten. Die Rolle des zweiten Arms ist dieselbe.

Bei einem linken Randkandidaten $(i,j)$ ist auf dem zweiten Stapel nur der Vorgänger bis $j^-$ als aktiv bekannt. Bis $j-1$ folgen darauf lauter Erfolge, also gilt $E(W^+)$ bis $j-1$. Die einzelne fehlende letzte Beobachtung kann die untere Schranke für das Minimum um höchstens eine feste Zahl verschlechtern. Auf dem ersten Stapel gilt die Bedingung bis $i$. Beim rechten Kandidaten sind die Rollen vertauscht.

**Rückwärts.** Am linken Kandidaten $(i,j)$ mit $|Z_{ij}|\le D_0$ ist auf dem ersten Stapel zusätzlich $E(W^-)$ an den rückwärts gelesenen **Laufenden** nötig, einschließlich des Ausgangspunkts des Stapels als letzter Prüfzeit. Im Einzelgitter wird diese Aussage nicht benutzt. Auf dem Randweg der jeweils kleinsten ersten Laufzahl musste, solange diese Zahl weiter stieg, der jeweils nächste zweite Lauf verworfen werden. Für jeden so getesteten Laufendpunkt $d$ und das Ende $e$ des Blocks gilt daher wie in Hilfssätze §2

$$
             U_d-U_e\ge-2C_1\rho-|c_{d,j_1}-c_{e,j_1}|
$$

mit dem Zähler $j_1$ nach dem getesteten zweiten Lauf. Wenn dieser Lauf nicht mehr vor Erreichen des Vorgängers ausgeführt wurde, ist $e=i$ und $j_1=j$. Dann genügt der feste Betrag $D_0+C_1\rho$ statt $2C_1\rho$. Da $j_1\le j$ gilt, ist (7) auch auf der Testzeile anwendbar. Die Absorption ergibt $W^-_{i-d}\ge W^-_{i-e}-C_3\rho$ mit fester Ausnahme im möglichen ersten rückwärts gelesenen Block. Das gibt die behauptete notwendige Bedingung, am rechten Kandidaten entsprechend auf dem zweiten Stapel.

## 4. Wechsel zum unabhängigen Maß

Wir behandeln den ersten Stapel. Beim zweiten sind die Änderungen $q\mapsto q_B$ in den Bernoulli-Wahrscheinlichkeiten harmlos, da $q_B/q\in[1/2,2]$ ist.

### 4.1 Die Beta-Mischung

Für die verborgene Misserfolgswahrscheinlichkeit $\theta$ mit Mittel $q$ und Prior-Masse $S_0$ setze $D(\lambda)=\mathbb E e^{\lambda(\theta-q)}$. Partielle Integration in der Beta-Dichte ergibt

$$
           S_0 D'(\lambda)
                 =\lambda\mathbb E[\theta(1-\theta)
                                      e^{\lambda(\theta-q)}].
$$

Bei $0\le\lambda\le S_0/2$ folgt $(S_0-\lambda)D'\le \lambda q D$ wegen $\theta(1-\theta)\le\theta$. Bei $-S_0/2\le\lambda\le0$ gilt die umgekehrte Ungleichung. Daher ist $\log D(\lambda)\le Cq\lambda^2/S_0$ für $|\lambda|\le S_0/2$.

Der Quotient der Wahrscheinlichkeit eines Wortes mit $f$ Misserfolgen unter der Beta-Mischung und unter unabhängigen Versuchen mit Wahrscheinlichkeit $q$ ist wie in Linear §3.2 durch $D((f-iq)/(q(1-q)))$ beschränkt. Solange $f\le \eta A+2$ und $i\le N$ liegt das Argument im angegebenen Bereich. Im Fall $R_i=r$ ist der Quotient daher höchstens

$$
                       \exp\big(C r^2(1+a)/A\big).                  \tag{8}
$$

Die Ausnahme in §2 folgt unmittelbar, ohne Summieren über Beobachtungszeiten. Die Wahrscheinlichkeit $\Pr(\theta>2q)$ ist durch die eben bewiesene Schranke bei $\lambda=c S_0$ höchstens $e^{-c' A}$. Sonst ist die Zahl der Misserfolge unter $N$ Ziehungen bedingt durch eine Binomialzahl mit Mittel höchstens $2M$ dominiert. Ihr Exponentialmoment zum Exponenten eins ist höchstens $\exp(2M(e-1))$, was die behauptete Schranke bei ausreichend kleinem $u$ ergibt. Für den zweiten Stapel verwende $2q_B$ und summiere über die beiden Möglichkeiten, dass ein Stapel mehr als $\eta A/2$ Misserfolge besitzt.

### 4.2 Unabhängige Viertel und Höhenklassen

Auf dem Laufgitter ist bei $i>0$ ein Misserfolg an der Stelle $i$ nötig. Unter dem unabhängigen Maß kostet dies den Faktor $q=\omega_i$. Wir halten dann dieses letzte Ergebnis fest und teilen die übrigen $i-1$ Ergebnisse in vier aufeinanderfolgende Stücke annähernd gleicher Länge. Auf dem Einzelgitter entfällt das Fixieren, dort teilt man alle $i$ Ergebnisse in vier Stücke. Die folgenden Schranken gelten mit vergrößerten Konstanten auch bei kleinen Längen, bei denen einzelne Stücke leer sind.

Wie in Linear §3.2 lese das letzte Stück rückwärts mit umgekehrtem Vorzeichen der zentrierten Schritte, alle anderen vorwärts. Für $r$ über einer festen Konstante muss in einem Stück eine Teilsumme im Betrag größer als $c r\sqrt{1+a}$ vorkommen, da das festgehaltene Ergebnis nur einen beschränkten Betrag beiträgt. Für jede Möglichkeit der Überschreitung kippe bis zum ersten Überschreiten in der betreffenden Richtung nur dieses eine Stück durch den Faktor $e^{\lambda Y}/\mathbb E e^{\lambda Y}$ pro Schritt, mit $Y$ dem zentrierten Schritt in der betreffenden Richtung und

$$
                 \lambda=c_1\min(r/\sqrt{1+a},1).
$$

Wegen der beschränkten Schritte und der Varianz $O(q)$ gilt $\log\mathbb E e^{\lambda Y}\le Cq\lambda^2$ für $|\lambda|\le1$. Das Verhältnis der ursprünglichen zur gekippten Wahrscheinlichkeit ist bei der Überschreitung höchstens

$$
          \exp\left(-c_2\min(r^2,r\sqrt{1+a})\right)
$$

für genügend kleines $c_1>0$. Alle Misserfolgswahrscheinlichkeiten bleiben zwischen $c q$ und $C q$, die Erfolgswahrscheinlichkeiten sind von null getrennt und die Änderung der Wahrscheinlichkeit ist höchstens $Cq\min(r/\sqrt{1+a},1)$. Die vier Stücke bleiben voneinander unabhängig.

Wegen $1+a\le 1+M\le u A$ und $r\sqrt{1+a}\le C((u+\eta)A+1)$ kann die Exponentialschranke (8) in die letzte Abschätzung aufgenommen werden. Wie in Linear darf man so nach dem Festlegen von $r$ die Bedingung $R_i=r$ weglassen, in (6) aber $r$ stehen lassen. Man summiert dazu höchstens acht Möglichkeiten aus den gekippten Maßen mit gemeinsamem Faktor

$$
           C\omega_i\exp(-c_3\min(r^2,r\sqrt{1+a})).                 \tag{9}
$$

Für kleine $r$ genügt das unveränderte unabhängige Maß mit einer größeren Konstanten. Alle festen Potenzen von $r$ sind mit (9) summierbar. In einem mittleren Viertel ohne Kippung kostet eine Intervallbedingung der Breite $d$ an $X_i$ oder $U_i$ höchstens $C(1+d)/\sqrt{1+a}$, selbst bei festem übrigen Wort. Dies folgt aus der maximalen Binomialmasse und der festen Skalierung. Auch für $Z_{ij}$ gilt dies bei festem zweiten Stapel, da nach (1) die Steigung in $U_i$ von null getrennt ist. Bei Weglassen von Bedingungen gilt die Intervallschranke auf dem Teil der möglichen Endwerte im zulässigen Bereich. Dieser Teil ist bei festem anderem Stapel ein Intervall von Zählerständen. Dasselbe gilt in der anderen Richtung.

## 5. Überleben auf den einzelnen Stücken

Wir zeigen unter jedem Maß aus §4.2 zum einen die Vorwärtsschranke

$$
             \Pr(E(W^+)\text{ bis zum Ende des ersten Viertels})
                         \le C(1+r)/\sqrt{1+a}
$$

und zum anderen am Laufendpunkt $i>0$ die Rückwärtsschranke

$$
       \Pr(E(W^-)\text{ an den Prüfzeiten im letzten Viertel})
             \le \frac{C(1+r)}{\sqrt{1+a}}(1+a/H)^\gamma ,
                      \qquad\gamma=1/16.                             \tag{10}
$$

Diese beiden Ereignisse werden unabhängig, jeweils nur auf dem genannten Viertel, geprüft.

### 5.1 Überleben über einer festen Grenze

Betrachte nach einer beliebigen Stoppzeit in dem verwendeten Viertel die nächsten $d$ Schritte in der festgelegten Leserichtung. Unter den gekippten Maßen haben wir wie in Linear §3.3 durch Kopplung einen Vergleichsweg mit nichtnegativem Drift, Schrittvarianz mindestens $c q$, beschränkten Inkrementen und im $l$-ten Schritt höchstens dem Drift

$$
          D_l=C q(1+r)/\sqrt{1+a}+Cu q/\sqrt{H+q(l-1)} .
$$

Für die Kopplung erhöhe die Wahrscheinlichkeit des günstigen Schritts bis zum größeren der möglichen Werte, einschließlich des ungekippten Wertes. Beide Misserfolgswahrscheinlichkeiten bleiben von der Größenordnung $q$. Der erste Summand überwiegt auch den Anteil $Cr\sqrt{1+a}/L$ der Neigung, da $1+a\le u A$. Im ersten Viertel kann der zweite Summand entfallen, weil dort alle Nenner in (6) mindestens $c\sqrt{1+a}$ betragen. Bei der rückwärtigen Leserichtung kann ein späterer Neustart den zeitabhängigen Anteil nur verringern.

Bezeichne die Überlebenswahrscheinlichkeit des Vergleichswegs ab null oberhalb von $-J$ bis Zeit $m$ mit $s_m$, $J\ge0$. Es gilt

$$
        s_m\le\frac{C}{\sqrt{1+qm}}\left(
                      1+J+\sum_{l=1}^m D_l s_{l-1}\right).           \tag{11}
$$

Für $qm\le1$ oder $J\ge\sqrt{qm}$ genügt die triviale Schranke. Sonst stoppe wie in Linear (9) bei unterem oder oberem Austritt aus $[-J,\sqrt{qm}]$ oder bei $m$. Das um $J$ verschobene Quadrat gewinnt vor dem Stopp bedingt mindestens $c q$. Die Endhöhe hat Mittel höchstens $J+\sum D_l s_{l-1}$ nach dieser Verschiebung und liegt zwischen $-C$ und $2\sqrt{qm}+C$. Ihr zweites Moment ist daher höchstens $C\sqrt{qm}(1+J+\sum D_l s_{l-1})$. Die Wahrscheinlichkeit des oberen Austritts folgt aus dem ersten Moment, die des Erreichens der Zeit $m$ aus dem zweiten nach Division durch $c q m$. Dies beweist (11).

Für $1+r\ge\sqrt{1+a}$ ist (12) unten trivial, da $qd\le a$. Im anderen Fall iteriere (11) höchstens bis zur Zeit $\min(d,\max(1,\lfloor(1+a)/(q(1+r)^2)\rfloor))$. Bis dann gilt

$$
         \sum_{l\le m} D_l/\sqrt{1+q(l-1)}
                        \le C+Cu\log(1+a/H).
$$

Dies folgt durch Summation des konstanten Anteils bis zur gewählten Grenze und für den anderen Anteil durch Vergleich mit dem Integral von $1/\sqrt{(1+x)(H+x)}$. Im Vorwärtsfall entfällt der logarithmische Anteil. Wie in Linear (10) folgt für das Überleben oberhalb von $-J$ während der $d$ Schritte nach dem Neustart die obere Schranke

$$
       \frac{C(1+J)(1+r)}{\sqrt{1+qd}}(1+a/H)^\gamma ,                \tag{12}
$$

mit entfallendem letzten Faktor im Vorwärtsfall. Dafür genügt eine feste kleine obere Schranke für $u$.

### 5.2 Rekorde, auch bei rückwärts gelesenen Läufen

Im Vorwärtsfall hat an jeder Rekordzeit der nächste strikte Tiefstand mit bedingter Wahrscheinlichkeit mindestens $c>0$ entweder einen Rückgang größer als $C_3\rho$ oder er tritt bis zum Ende des Stücks nicht mehr ein. Denn mit fester positiver Wahrscheinlichkeit kommt innerhalb der nächsten $\lfloor c_4/q\rfloor+1$ Schritte der erste Misserfolg. Bei kleiner Konstante $c_4$ liegen die bis dahin angesammelten positiven Beträge der Erfolge und der Neigung aus (6) zusammen unter einer kleinen Konstante. Der Misserfolg bewirkt daher die geforderte Abnahme. Ist das verbleibende Stück kürzer, kann man die Schritte für diese Überlegung unabhängig verlängern. Falls der Misserfolg erst im verlängerten Teil eintritt, liegen im wirklichen Rest nur Erfolge. Die Abschätzung ist somit gleichmäßig.

Rückwärts wird zunächst ein anderer, an den Prüfzeiten identischer Weg benutzt. Am Endpunkt $i$ ist der Misserfolg fest. Setze $B_l=1$ bei einem Misserfolg an Stelle $l$ und sonst null. Für $1\le d<i$ betrachte

$$
           \widehat X_d=\frac1P\sum_{l=1}^d(B_{i-l}-q).
$$

An jeder rückwärtigen Prüfzeit, also bei $B_{i-d}=1$, gilt exakt $\widehat X_d=X_{i-d}-X_i$, da der ausgetauschte Endpunkt ebenfalls ein Misserfolg ist. Die Prüfzeiten sind in der neuen Leserichtung Stoppzeiten. Mit derselben Neigung wie in (6) ist der Weg zwischen zwei Prüfzeiten streng fallend, bis auf den positiven Sprung an der nächsten Prüfzeit. An jeder Prüfzeit hat die nächste eine feste Wahrscheinlichkeit, einen Rückgang größer als $C_3\rho$ zu liefern oder vor dem Ende nicht mehr zu erscheinen. Dazu genügen $C_5/q$ aufeinanderfolgende Erfolge, aufgerundet, mit großer fester Konstante $C_5$. Sie treten mit einer von null getrennten Wahrscheinlichkeit ein, weil die Misserfolgswahrscheinlichkeiten höchstens $Cq$ und die Erfolgswahrscheinlichkeiten von null getrennt sind. Die Abnahme pro Erfolg beträgt mindestens $c q$, die nächste Aufwärtsbewegung höchstens eine feste Zahl.

Falls beim Rückwärtslesen innerhalb von $d$ Schritten zu allen Prüfzeiten die Grenze $-J$ eingehalten werden muss, reicht (12) mit einem festen Zuschlag zu $J$ und mit der halben Länge. Denn die Wahrscheinlichkeit, dass in der letzten Hälfte kein Misserfolg auftritt, ist höchstens $C e^{-c q d}$. Sonst ist bis zur halben Länge jede Stelle durch die nächste Prüfzeit von unten beschränkt bis auf einen einzigen beschränkten Aufwärtssprung. Dies folgt aus dem Abstieg zwischen zwei Prüfzeiten. Die angegebene exponentielle Wahrscheinlichkeit wird in (12) aufgenommen.

Für (10) zerlege das jeweilige Viertel nun wie in Linear §3.3 bei $m$ kleinen Abnahmen nach dem ersten strikten Unterschreiten in höchstens $m+2$ Abschnitte. Einer hat mindestens die Viertellänge geteilt durch $m+2$. Für diesen Abschnitt verwende (12) bis vor den letzten Schritt, im Rückwärtsfall in der eben erklärten Form. Vor und nach diesem Abschnitt bleiben durch Bedingen an den Rekordzeiten die Faktoren $(1-c)^{\max(0,m-1)}$. Bei fehlendem ersten Unterschreiten gilt (12) direkt. Die Summation über $m$ und die mögliche Position des langen Abschnitts kostet nur eine feste Konstante wegen des geometrischen Abfalls. Damit ist (10) einschließlich der Vorwärtsversion gezeigt.

Für die volle Länge benutzen wir wie in Linear (11) das unabhängige Maß vor der Kippung und das geometrische Mittel des Höhen- und des Rekordereignisses. Die eben bewiesenen geometrischen Abnahmeschranken gelten unter diesem Maß in beiden Richtungen. Beim rückwärtigen Laufgitter fehlt der letzte Test am Stapelstart in der obigen Darstellung mit $\widehat X$. Diese eine zusätzliche Prüfzeit kann die Zahl der Rekorde um höchstens eins erhöhen. Auf $E(W^-)$ ist ihre mögliche zusätzliche Abnahme nach dem ersten Unterschreiten klein. Falls das erste Unterschreiten erst dort eintritt, kann der Überschuss groß ausfallen, weil dieser letzte Schritt ein ganzer Anfangslauf sein kann. Daher ist hier eine zusätzliche Behandlung des Überschusses nötig.

Dasselbe gilt für den ersten rückwärtigen Übertritt an einem früheren Laufende, da auch dort ein ganzer Lauf zwischen den Prüfzeiten liegt. Unter dem unabhängigen Maß bei festgehaltenem letztem Misserfolg ist die Wahrscheinlichkeit eines Abstands zwischen Prüfzeiten über $J/q$ höchstens

$$
                        C(1+a)e^{-cJ}.
$$

Denn außer beim Start des Rückwärtswegs ist für eine mögliche Ausgangsstelle ein Misserfolg nötig. Dieser trägt vor der Summation über die höchstens $i$ Stellen den Faktor $q$ bei. Die danach in der Leserichtung benötigten Erfolge liefern den exponentiellen Faktor. Die letzte Strecke bis zum Stapelanfang ist damit ebenfalls erfasst. Bei Abständen unter der angegebenen Schranke kostet eine erste Überschreitung höchstens $C(1+J)$.

Insgesamt folgt für beliebig großes festes $B>0$, für $m\ge a$ und genügend große feste Konstante $C_B$

$$
 \begin{split}
 \Pr\big(&R_i=r,\ E(W^\pm),\,
             \min W^\pm<-C_B\log(m+2),\
             \text{zulässiger Endzähler}\big)\\
       &\le C_B\omega_i e^{-c r}(m+2)^{-B}.                         \tag{13}
 \end{split}
$$

Bei $W^-$ sind nur die Prüfzeiten im Minimum gemeint. Der Endzähler fordert den letzten Misserfolg im Laufgitter und $F_i\le\eta A$. Zum Beweis setze $J=C'\log(m+2)$. Verwende die geometrische Schranke für mehr als $J$ kleine Abnahmen und bei Bedarf die Schranke für überlange Läufe. Kombiniere diese Ausnahmen wie in Linear (11) mit der Wahrscheinlichkeit der Höhenklasse, die unter dem unabhängigen Maß durch den Faktor in (9) beschränkt ist. Der Quotient (8) lässt sich auch nach Halbierung der Exponenten durch das geometrische Mittel absorbieren. Die Fixierung des letzten Ergebnisses kostet einmal $\omega_i$. Das gibt (13). Bei einem Vorwärtsweg nur bis $i-1$ wie am zweiten Stapel eines linken Kandidaten wird der letzte beschränkte Schritt in $C_B$ aufgenommen.

### 5.3 Folgerung für (4)

Für jeden aktiven Punkt fordern wir auf jedem Stapel das Vorwärtsereignis bis zum Ende seines ersten Viertels. Diese Bedingungen kosten unter den gekippten Maßen höchstens $C(1+r)(1+r')/\sqrt{(1+a)(1+b)}$ nach (10). Bei festem anderen Stapel und festgehaltenen übrigen Ergebnissen fordere im längeren der beiden Stapel die Bedingung an $Z_{ij}$ mittels eines unveränderten mittleren Viertels nach §4.2. Der Zusatzfaktor $1+|U_i|/\sqrt{1+k}$ ist durch $C(1+r)$ beschränkt. Nun summiere über $r,r'$ mit (9). Das beweist (4).

## 6. Ränder im Laufgitter

Wie in Linear §4 genügt der linke Kandidat. Diesmal zählen wir die Zeiten **einschließlich** des getesteten zweiten Laufs, also $i,j$ am Kandidaten. Dann ist auf dem zweiten Stapel die Vorwärtsbedingung bis $j-1$ nötig und auf dem ersten Stapel sind beide Richtungen erforderlich. Setze

$$
           I_a=\log(a+2)+u a/\sqrt{H+a},\qquad
           J_k=\log(k+2)+u k/\sqrt{M+1}.
$$

Wende (13) zunächst mit $m=k$ und $B=10$ auf beiden Stapeln an. Der gesamte Fehler je Punkt ist höchstens $C\omega_i\omega_j(k+2)^{-10}$ wegen der Unabhängigkeit und der für den jeweils anderen Stapel nötigen Endpunktbedingung. Die angefügten Neigungen in (6) kosten bis zur vollen Länge höchstens $C(1+r)u a/\sqrt{H+a}$. Damit ergibt sich aus den beiden Richtungen am ersten Stapel

$$
            |X_i|\le C(1+r)J_k .
$$

Die gesamte Änderung von $c$ vom Start bis zum Kandidaten ist nach (2) höchstens

$$
          C u k/\sqrt{M+1}
                   +Cu\frac{\sqrt{M+1}}A\big(|X_i|+|Y_j|\big).
$$

Dies folgt mit $F_i+G_j=q i+q_B j-P(X_i+Y_j)$. Aus den festen Schranken für $|Z|$ an beiden Enden folgt durch Absorption wie in (7)

$$
            |Y_j|\le C(1+r)J_k .
$$

Das Vorwärtsereignis bis $j-1$ samt (13) und dem festen Endergebnis liefert außerdem $Y_l\ge-C(1+r')J_k$ für alle $l\le j$. Daher ist auf dem letzten Viertel des zweiten Stapels

$$
                Y_{j-d}-Y_j\ge-C(1+r+r')J_k
$$

nötig. Nach Abtrennung des festgehaltenen letzten Schritts genügt (12) ohne den zeitabhängigen Anteil der Neigung, also ohne $(1+b/H)^\gamma$. Wie in Linear §4.1 gilt zusätzlich auf dem ersten Stapel $|X_i|\le C(1+r)I_a$ bis auf einen separaten Fehler $C\omega_i e^{-c r}(a+2)^{-10}$ durch (13) mit $m=a$. Dieser Fehler darf mit den eben hergeleiteten Bedingungen auf dem zweiten Stapel kombiniert werden.

Bei $b\ge k/2$ benutzen wir diese letzte Schranke für $X_i$ und auf dem ersten Stapel die beiden äußeren Viertel nach (10). Bei festem ersten Stapel verlangen wir auf dem zweiten das Vorwärtsereignis im ersten Viertel, die eben gezeigte Rückwärtsbedingung im letzten Viertel und $|Z_{ij}|\le D_0$ in einem unveränderten mittleren Viertel. Wie in Linear (17) ergibt sich bis auf den allgemeinen Fehler nach Summation der Höhenklassen die Schranke

$$
       C\omega_i\omega_j
        \left(1+\frac aH\right)^\gamma
              \frac{I_a}{(1+a)^{3/2}}\frac{J_k}{(1+b)^{3/2}}.         \tag{14}
$$

Bei $a\ge k/2$ benutzen wir die Intervallbedingung am ersten Stapel bei festem zweiten, auf dem ersten beide äußeren Viertel und auf dem zweiten die Vorwärtsbedingung mit oder ohne die Rückwärtsbedingung im letzten Viertel. Es folgt entsprechend

$$
      C\omega_i\omega_j
           \frac{(1+a/H)^\gamma}{(1+a)^{3/2}}
           \min\left(\frac1{\sqrt{1+b}},\frac{J_k}{1+b}\right).      \tag{15}
$$

In beiden Rechnungen stehen alle Bedingungen an den äußeren Vierteln bei festen Werten von $r,r'$ vor der Wahl der unveränderten mittleren Viertel fest. Die rechte Seite benötigt nur geometrische Höhenfaktoren aus (9), mit denen sämtliche auftretenden Polynomfaktoren in $r,r'$ summierbar sind.

Bei $k=q(i+j)\ge K\ge1$ ist auf dem längeren Stapel $\omega=q$. Für den kürzeren ergeben die Faktoren $\omega$ in der Summe eine Einzelmasse eins bei null und sonst die Schrittweite $q$ über der skalierten Zeit. Die Rechnung von Linear (18), (19) gilt daher mit einem zusätzlichen Faktor $q$ pro Schicht. Genauer erhält man aus (14) und dem geometrischen Mittel des Minimums in (15) für die ganze Schicht zusammen höchstens

$$
 C q\left[
        \left(\frac{M+1}{H}\right)^{2\gamma}
                               \frac{J_k}{(1+k)^{3/2}}
       +\left(\frac{M+1}{H}\right)^\gamma
                               \frac{\sqrt{J_k}}{(1+k)^{5/4}}
       +(1+k)^{-9}\right].
$$

Die Summen werden wie dort mit den Integralen verglichen. Dies ist mit Konstanten unabhängig von $q$ möglich, da sich alle Faktoren beim Verschieben der skalierten Zeiten um höchstens $q$ um höchstens feste Faktoren ändern, einschließlich der Faktoren mit $H\ge1$. Über $k\ge K$ liefern die logarithmischen Anteile die Schranke $C(K+1)^{-1/4}\log^2(K+2)$ und die übrigen $C(u+\sqrt u)$. Für den rechten Kandidaten gilt die gespiegelte Rechnung. Dies beweist (5).

Auf dem Laufgitter folgt aus (4) für $l=i+j\ge1$, $k=ql$ und $c'>0$ außerdem

$$
 \sum_{i+j=l}\mathbb E\left[
       w_{ij}\left(1+\frac{|U_i|}{\sqrt{1+k}}\right)
                           e^{-c'|Z_{ij}|/\sqrt H}\right]
     \le Cq\min\left(1,\frac{\sqrt H}{\sqrt{1+k}}\right).            \tag{16}
$$

Für $l=0$ ersetzt man den Vorfaktor $q$ durch eins. Dieselbe Aussage gilt mit $H$ durch eins ersetzt im Exponentialfaktor und im Zähler rechts. Ohne Exponentialfaktor gilt die Schranke $Cq$ für $l\ge1$. Dies ist die Intervallzerlegung aus Linear (12). Auf dem Einzelgitter ersetzt man $q$ durch $1/q$ als Vorfaktor, da dort $\omega_i=\omega_j=1$ ist. $\square$

## 7. Gemeinsame Tiefstände auf dem Einzelgitter

Wir benötigen eine Verstärkung von (4) für die Ableitung am Ursprung. Es seien beide Anfangsmittel $p=1-q$ gleich, also $U_0=V_0=0$. Nehme zusätzlich an, dass

$$
         c_{ij}=(T_0+j-S_0-i)\,f(i,j,U_i)/L,
$$

mit $f\ge0$, nicht zunehmend bei Erhöhung von $i$ oder $j$ bei festgehaltener Höhe und mit Lipschitzkonstante von $c$ in $U_i$ höchstens $1/2$. Dies genügt bei allen Höhen zwischen den in einem Abschnitt beobachteten Höhen. Es gelte $|c_{00}|\le C_1\rho$. Hier wird ausschließlich das Einzelgitter benutzt. Es gibt eine genügend kleine feste obere Schranke für $\rho$, unter der

$$
 \sum_{i+j=l}\mathbb E[w_{ij}(-X_i)_+]
           \le \frac{C\rho}{q}
                     \frac{\log^2(2+ql)}{\sqrt{1+ql}}
                         \qquad(0\le l\le N)                          \tag{17}
$$

gilt, mit einer von weiterer Verkleinerung von $\rho$ unabhängigen Konstanten. Alle hier gezählten Punkte sind weiterhin zulässig.

### 7.1 Deterministische Abnahme

Betrachte einen aktiven Punkt und gehe einen zu ihm führenden Weg über tatsächlich ausgewählte Vorgänger ab. Jedes neue strikte Minimum beider bisher gelesenen Höhen kann höchstens um $C\rho$ tiefer liegen als das bisherige gemeinsame Minimum. Für einen neuen Tiefstand an einem Zug des ersten Arms sei $d$ der Anfang seines gegenwärtigen Blocks, $e$ die erreichte Stelle und $j$ die feste zweite Zeit. Falls $c_{ej}\le0$, ist $U_e\ge V_j-C_1\rho$ nach (3). Sonst gilt wegen des positiven Massenunterschieds am Ende $c_{dj}\ge c_{ej}-|U_e-U_d|/2$. Dabei kann man die Höhe von Stelle $d$ beim Vergleich festhalten und die Lipschitzschranke am Ende verwenden. Wegen $Z_{dj}\le C_1\rho$ und $Z_{ej}\ge-C_1\rho$ folgt $U_e\ge U_d-4C_1\rho$. Beim zweiten Arm gilt entsprechend für $c_{ie}\ge0$ bereits $V_e\ge U_i-C_1\rho$. Ist $c_{ie}<0$, gilt $c_{id}\le c_{ie}$, da die erste Höhe sich nicht ändert. Das gibt dieselbe Abnahmeschranke für den zweiten Arm. Am ersten Block gilt die angenommene Schranke am Start.

### 7.2 Rekordzahl bis zu einer gegebenen Tiefe

Für jeden der beiden Stapel betrachte die strikten absteigenden Rekordzeiten seiner normierten Höhe, beginnend bei null. Solange wir im zulässigen Bereich liegen, besteht an jeder Rekordzeit eine mindestens feste bedingte Wahrscheinlichkeit, dass der nächste Rekord um mindestens $c>0$ tiefer liegt oder bis zum Ende kein weiterer Rekord im betrachteten Bereich auftritt. Denn ein Misserfolg innerhalb von $\lfloor c'/q\rfloor+1$ Schritten hat bei genügend kleiner Konstante $c'$ eine von null getrennte Wahrscheinlichkeit und bewirkt eine solche Abnahme. In einem solchen Abschnitt wachsen die Höhen pro Erfolg höchstens um $Cq$, während der Misserfolg um mindestens eine feste Zahl absenkt. Stopp am Ende des Stapels oder am Verlassen des zulässigen Bereichs ist erlaubt. Diese Aussagen brauchen nur, dass die Misserfolgswahrscheinlichkeiten bis dahin zwischen $c q$ und $C q$ liegen. Das folgt unmittelbar aus der Posteriorformel bei $F_i\le\eta A$ bzw. $G_j\le\eta A$.

Durch sukzessives Bedingen an den Rekordzeiten folgt für $m$ aufeinanderfolgende Rekorde nach null mit gesamter Tiefe $D_m$

$$
          \mathbb E[e^{-D_m}\mathbf1_{\{\text{alle erreicht}\}}]
                                  \le (1-c'')^m
$$

für ein festes $c''>0$. Es genügt, auf den einzelnen Stapeln bis zur Zahl $\eta A$ der eigenen Misserfolge zu stoppen. Dies kann höchstens mehr Rekorde zulassen als die gemeinsame Begrenzung bei Endpunkten, die wir betrachten. Für jedes $b\ge1$ gilt daher mit Wahrscheinlichkeit mindestens $1-C e^{-c b}$ auf beiden Stapeln zugleich für alle erreichten Rekordzahlen

$$
                         m\le C (D_m+b).                              \tag{18}
$$

Tatsächlich summiere die exponentielle Markov-Schranke über $m\ge C b$ mit einer genügend großen Konstanten. Es ist keine Vereinigung über alle Beobachtungszeiten nötig.

Jeder neue gemeinsame Tiefstand auf dem Weg ist ein Rekord des jeweiligen Stapels. Alle bis zum Endpunkt eingetretenen Rekorde haben Tiefe höchstens der gemeinsamen Endtiefe $D$. Nach (18) und §7.1 folgt daher $D\le C\rho(D+b)$, also bei hinreichend kleinem $\rho$ die Schranke $D\le C'\rho b$. Dies gilt zugleich für alle zulässigen aktiven Wege, weil (18) eine Aussage auf den Stapeln allein ist. Insbesondere gibt es eine Zufallsvariable $B_*$ mit $\Pr(B_*>b)\le C e^{-c b}$ für $b\ge1$, so dass an allen solchen Punkten $X_i\ge-C\rho B_*$ gilt. Dazu kann man die kleinste ganze Zahl nehmen, ab der (18) zutrifft, und die beschränkten Umrechnungsfaktoren verwenden.

### 7.3 Summation

Setze $k=ql$ und $D_k=C_7\log(k+2)$ mit genügend großem festem $C_7$. Die Ausnahme $B_*>D_k$ kostet je Punkt höchstens $C\rho(k+2)^{-10}$ in der Erwartung von $w_{ij}(-X_i)_+$, durch Integrieren des exponentiellen Schwanzes. Auf dem Rest genügt $-C\rho D_k\le X_i\le0$. Wie in §3.4 von Linear fordern wir auf beiden Stapeln das Vorwärtsüberleben im ersten Viertel und auf dem ersten zusätzlich die Intervallbedingung in einem unveränderten mittleren Viertel. Die Schritte §§4 und 5 dieser Notiz liefern nach Summieren der Höhenklassen die Schranke

$$
             \frac{C\rho\,D_k(1+\rho D_k)}
                             {(1+a)\sqrt{1+b}} .
$$

Für die Summe über die Schicht ergibt das zunächst
$C\rho\log^3(k+2)/(q\sqrt{1+k})$, weil die Summe der inversen ersten Potenz einen weiteren Logarithmus kostet. Für die in (17) genannte stärkere Schranke nutzen wir die Endwertbedingung auch auf dem letzten Viertel des ersten Stapels. Alle Präfixe bis $i$ haben bei $B_*\le D_k$ die gemeinsame untere Schranke $X_d\ge-C\rho D_k$. Damit gilt $X_{i-d}-X_i\ge-C\rho D_k$. Im letzten Viertel kostet dies nach (12) ohne Neigung höchstens $C(1+r)(1+\rho D_k)/\sqrt{1+a}$. Die drei unabhängigen Viertel des ersten Stapels liefern insgesamt nach Summation der Höhenklassen mindestens die Verbesserung durch den Faktor $\min(1,C(1+\rho D_k)/\sqrt{1+a})$, bis auf eine feste Konstante.

Für $a\le k/2$ benutze die gröbere obere Schranke $C\rho D_k(1+\rho D_k)^2/((1+a)^{3/2}\sqrt{1+b})$ nur bei $a>D_k^2$. Auf dem Rest ist die Wahrscheinlichkeit des Vorwärtsereignisses beider Stapel allein höchstens $C/\sqrt{(1+a)(1+b)}$. Die Summe kostet daher höchstens $C\rho D_k^2/(q\sqrt{1+k})$, durch Summieren von $(1+a)^{-1/2}$ bis $D_k^2$ und $(1+a)^{-3/2}$ darüber. Bei $a>k/2$ genügt die erste Schranke mit $(1+a)^{-1}$. Die aufsummierten Ausnahmen sind ebenfalls in (17) enthalten. $\square$
