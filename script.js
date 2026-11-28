function gcd(a, b) {
  a = BigInt(a); 
  b = BigInt(b); 
  while (b !== 0n) { 
    const remainder = a % b;
    a = b; 
    b = remainder; 
  }
  return a < 0n ? -a : a; 
}

function gcdWithSteps(a, b) {
  let oldR = BigInt(a); 
  let r = BigInt(b); 
  const steps = []; 
  while (r !== 0n) { 
    const q = oldR / r; 
    const next = oldR % r; 
    steps.push({a: oldR, b: r, q, r: next}); 
    oldR = r; 
    r = next; 
  }
  return {gcd: oldR < 0n ? -oldR : oldR, steps}; 
}

function modInverse(a, modulus) {
  a = BigInt(a); 
  modulus = BigInt(modulus); 
  if (modulus <= 1n) throw new Error("El módulo debe ser mayor que 1."); 
  let oldR = a; 
  let r = modulus; 
  let oldS = 1n; 
  let s = 0n; 
  const steps = []; 
  while (r !== 0n) { 
    const q = oldR / r; 
    steps.push({a: oldR, b: r, q, r: oldR % r}); 
    [oldR, r] = [r, oldR - q * r]; 
    [oldS, s] = [s, oldS - q * s]; 
  }
  if (oldR !== 1n && oldR !== -1n) { 
    throw new Error("El inverso modular no existe porque el MCD no es 1."); 
  }
  let inverse = oldS % modulus; 
  if (inverse < 0n) inverse += modulus; 
  return {inverse, steps, gcd: oldR < 0n ? -oldR : oldR}; 
}

function modPow(base, exponent, modulus) {
  base = BigInt(base); 
  exponent = BigInt(exponent); 
  modulus = BigInt(modulus); 
  if (modulus <= 0n) throw new Error("El módulo debe ser positivo."); 
  if (exponent < 0n) throw new Error("El exponente no puede ser negativo."); 
  let result = 1n; 
  base = ((base % modulus) + modulus) % modulus; 
  while (exponent > 0n) { 
    if (exponent % 2n === 1n) result = (result * base) % modulus; 
    exponent = exponent / 2n; 
    base = (base * base) % modulus; 
  }
  return result; 
}

function isPrime(value) {
  const n = BigInt(value); 
  if (n < 2n) return false; 
  if (n === 2n) return true; 
  if (n % 2n === 0n) return false; 
  for (let divisor = 3n; divisor * divisor <= n; divisor += 2n) { 
    if (n % divisor === 0n) return false; 
  }
  return true; 
}

function generateKeys(pInput, qInput, eInput = "") {
  const p = BigInt(pInput); 
  const q = BigInt(qInput); 
  if (p === q) throw new Error("Los números primos p y q deben ser diferentes."); 
  if (!isPrime(p) || !isPrime(q)) throw new Error("Tanto p como q deben ser números primos."); 
  if (p > 1000000n || q > 1000000n) throw new Error("Utiliza primos de hasta 1 000 000."); 
  const n = p * q; 
  if (n <= 26n) throw new Error("El producto n debe ser mayor que 26 para cifrar todas las letras y el espacio de la tabla de equivalencias."); 
  const phi = (p - 1n) * (q - 1n); 
  let e; 
  if (String(eInput).trim() !== "") { 
    e = BigInt(eInput); 
    if (e <= 1n || e >= phi) throw new Error("El exponente e debe cumplir 1 < e < φ(n)."); 
    if (gcd(e, phi) !== 1n) throw new Error("El exponente e debe ser coprimo con φ(n)."); 
  } else { 
    e = 65537n; 
    if (e >= phi || gcd(e, phi) !== 1n) { 
      e = 3n; 
      while (e < phi && gcd(e, phi) !== 1n) { 
        e += 2n; 
      }
      if (e >= phi) throw new Error("No se encontró un exponente público válido."); 
    }
  }
  const inverseData = modInverse(e, phi); 
  const d = inverseData.inverse; 
  return {p, q, n, phi, e, d, inverseSteps: inverseData.steps}; 
}

function encryptText(text, keys) {
  if (!text.length) throw new Error("Escribe un mensaje antes de cifrarlo."); 
  const normalizedText = text.toUpperCase(); 
  const alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZ "; 
  const characters = Array.from(normalizedText); 
  const invalidCharacter = characters.find(character => !alphabet.includes(character)); 
  if (invalidCharacter !== undefined) { 
    throw new Error(`El carácter "${invalidCharacter}" no está permitido. Usa letras de A a Z y espacios, sin Ñ, tildes, números ni símbolos.`); 
  }
  const values = characters.map(character => BigInt(alphabet.indexOf(character))); 
  if (values.some(value => value >= keys.n)) { 
    throw new Error("El módulo n debe ser mayor que 26 para utilizar toda la tabla de equivalencias."); 
  }
  const encrypted = values.map(value => modPow(value, keys.e, keys.n)); 
  return {normalizedText, values: values.map(Number), encrypted}; 
}

function decryptValues(values, keys) {
  if (!values.length) throw new Error("Introduce al menos un valor cifrado."); 
  if (keys.n <= 26n) throw new Error("El módulo n debe ser mayor que 26 para utilizar la tabla de equivalencias."); 
  const alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZ "; 
  const decrypted = values.map(value => { 
    const cipher = BigInt(value); 
    if (cipher < 0n || cipher >= keys.n) { 
      throw new Error(`El valor ${cipher} debe estar entre 0 y n - 1.`); 
    }
    const plain = modPow(cipher, keys.d, keys.n); 
    if (plain < 0n || plain > 26n) { 
      throw new Error(`El bloque ${cipher} se descifró como ${plain}, que no corresponde a ninguna entrada de la tabla.`); 
    }
    return Number(plain); 
  });
  const text = decrypted.map(value => alphabet[value]).join(""); 
  return {decrypted, text}; 
}

function parseCipherInput(input) {
  const parts = input.trim().split(/[\s,;]+/).filter(Boolean); 
  if (!parts.length) throw new Error("Introduce una secuencia numérica."); 
  if (parts.some(part => !/^\d+$/.test(part))) { 
    throw new Error("Introduce únicamente números enteros separados por comas o espacios."); 
  }
  return parts.map(part => BigInt(part)); 
}

function renderSteps(container, steps) {
  container.innerHTML = ""; 
  steps.forEach((step, index) => { 
    const item = document.createElement("div"); 
    item.className = "math-step"; 
    const number = document.createElement("span"); 
    number.className = "math-step-number"; 
    number.textContent = String(index + 1).padStart(2, "0"); 
    const content = document.createElement("div"); 
    const title = document.createElement("strong"); 
    title.textContent = step.title; 
    const detail = document.createElement("p"); 
    detail.textContent = step.detail; 
    content.append(title, detail); 
    item.append(number, content); 
    container.append(item); 
  });
}

function showMessage(element, message, type = "success") {
  element.textContent = message; 
  element.className = `message ${type}`; 
}

function euclidStepsToUI(steps) {
  return steps.map((step, index) => ({ 
    title: `División ${index + 1}`, 
    detail: `${step.a} = ${step.q} × ${step.b} + ${step.r}` 
  }));
}

function setTextContent(element, text, className = "") {
  element.textContent = text; 
  if (className) element.className = className; 
}

let currentKeys = null; 
let lastCipher = []; 
const byId = id => document.getElementById(id); 

function navigate(viewName) {
  document.querySelectorAll(".view").forEach(view => { 
    view.classList.remove("active-view"); 
  });
  const selected = byId(`view-${viewName}`); 
  if (selected) selected.classList.add("active-view"); 
  document.querySelectorAll(".nav-link").forEach(link => { 
    link.classList.toggle("active", link.dataset.view === viewName); 
  });
  const activeLink = document.querySelector(`.nav-link[data-view="${viewName}"]`); 
  byId("breadcrumbCurrent").textContent = activeLink?.textContent.trim() || "Inicio"; 
  byId("sidebar").classList.remove("open"); 
  window.scrollTo({top: 0, behavior: "smooth"}); 
  updateKeyInfo(); 
}

document.querySelectorAll("[data-view]").forEach(button => { 
  button.addEventListener("click", () => navigate(button.dataset.view)); 
});

document.querySelectorAll("[data-go]").forEach(button => { 
  button.addEventListener("click", () => navigate(button.dataset.go)); 
});

byId("mobileMenu").addEventListener("click", () => { 
  byId("sidebar").classList.toggle("open"); 
});

if (window.lucide) window.lucide.createIcons(); 

function updateKeyInfo() {
  const publicInfo = currentKeys 
    ? `Clave pública: (e, n) = (${currentKeys.e}, ${currentKeys.n})` 
    : "Primero genera un par de claves RSA."; 
  const privateInfo = currentKeys 
    ? `Clave privada: (d, n) = (${currentKeys.d}, ${currentKeys.n})` 
    : "Se necesita la clave privada."; 
  byId("encryptKeyInfo").textContent = publicInfo; 
  byId("decryptKeyInfo").textContent = privateInfo; 
}

function keyCard(title, pill, values, isPrivate = false) {
  const card = document.createElement("div"); 
  card.className = "key-card"; 
  const head = document.createElement("div"); 
  head.className = "key-card-head"; 
  const name = document.createElement("strong"); 
  name.textContent = title; 
  const badge = document.createElement("span"); 
  badge.className = `key-pill${isPrivate ? " private" : ""}`; 
  badge.textContent = pill; 
  head.append(name, badge); 
  const valueGrid = document.createElement("div"); 
  valueGrid.className = "key-values"; 
  values.forEach(([label, value]) => { 
    const cell = document.createElement("div"); 
    const small = document.createElement("small"); 
    small.textContent = label; 
    const code = document.createElement("code"); 
    code.textContent = String(value); 
    cell.append(small, code); 
    valueGrid.append(cell); 
  });
  card.append(head, valueGrid); 
  return card; 
}

function showPrimeStatus(message, type = "") {
  const existing = byId("primeValidation"); 
  if (!existing) return; 
  existing.textContent = message; 
  existing.className = `key-status ${type}`; 
}

function validatePrimeInputs() {
  const pValue = byId("primeP").value.trim(); 
  const qValue = byId("primeQ").value.trim(); 
  if (!pValue || !qValue) { 
    showPrimeStatus("Ingresa los dos números primos."); 
    return false; 
  }
  const p = BigInt(pValue); 
  const q = BigInt(qValue); 
  if (!isPrime(p) || !isPrime(q)) { 
    showPrimeStatus("Uno o ambos números no son primos.", "error"); 
    return false; 
  }
  if (p === q) { 
    showPrimeStatus("Los números p y q deben ser diferentes.", "error"); 
    return false; 
  }
  showPrimeStatus("✓ p y q son números primos.", "success"); 
  return true; 
}

function randomPrime(min = 17, max = 997) {
  const candidates = []; 
  for (let number = min; number <= max; number++) { 
    if (isPrime(number)) candidates.push(number); 
  }
  if (!candidates.length) throw new Error("No se encontraron primos en el rango indicado."); 
  return candidates[Math.floor(Math.random() * candidates.length)]; 
}

function generateRandomPrimes() {
  let p = randomPrime(); 
  let q = randomPrime(); 
  while (p === q) { 
    q = randomPrime(); 
  }
  byId("primeP").value = p; 
  byId("primeQ").value = q; 
  validatePrimeInputs(); 
}

function setupRandomPrimeButton() {
  if (byId("generatePrimes")) return; 
  const form = byId("keyForm"); 
  const fieldRow = form.querySelector(".field-row"); 
  if (!fieldRow) return; 
  const button = document.createElement("button"); 
  button.type = "button"; 
  button.id = "generatePrimes"; 
  button.className = "btn key-random-btn"; 
  button.innerHTML = '<i data-lucide="shuffle"></i> Generar primos'; 
  button.addEventListener("click", generateRandomPrimes); 
  fieldRow.append(button); 
  if (window.lucide) window.lucide.createIcons(); 
}

function renderKeyParameters(keys) {
  const result = byId("keyResults"); 
  const status = byId("keyStatus"); 
  byId("keyN").textContent = String(keys.n); 
  byId("keyPhi").textContent = String(keys.phi); 
  byId("keyEValue").textContent = String(keys.e); 
  byId("keyD").textContent = String(keys.d); 
  status.className = "key-status success"; 
  status.innerHTML = '<i data-lucide="check-circle"></i><span>Claves generadas correctamente.</span>'; 
  result.className = "key-result"; 
  result.innerHTML = ""; 
  result.append(
    keyCard("Clave pública", "PÚBLICA", [["e", keys.e], ["n", keys.n]]), 
    keyCard("Clave privada", "PRIVADA", [["d", keys.d], ["n", keys.n]], true) 
  );
  if (window.lucide) window.lucide.createIcons(); 
}

function buildKeySteps(keys) {
  return [ 
    {title: "Ingreso de números primos", detail: `p = ${keys.p} y q = ${keys.q}. Son primos distintos.`}, 
    {title: "Cálculo del módulo n", detail: `n = p × q = ${keys.p} × ${keys.q} = ${keys.n}.`}, 
    {title: "Cálculo de la función phi", detail: `φ(n) = (p − 1)(q − 1) = ${keys.p - 1n} × ${keys.q - 1n} = ${keys.phi}.`}, 
    {title: "Elección del exponente público", detail: `e = ${keys.e}. Se cumple 1 < e < φ(n) y MCD(e, φ(n)) = ${gcd(keys.e, keys.phi)}.`}, 
    {title: "Cálculo del exponente privado", detail: `d = ${keys.d}, porque e × d mod φ(n) = ${(keys.e * keys.d) % keys.phi}.`}, 
    {title: "Generación de las claves", detail: `Clave pública: (${keys.e}, ${keys.n}). Clave privada: (${keys.d}, ${keys.n}).`} 
  ];
}

byId("keyForm").addEventListener("submit", event => {
  event.preventDefault(); 
  try { 
    const p = byId("primeP").value.trim(); 
    const q = byId("primeQ").value.trim(); 
    const e = byId("publicE").value.trim(); 
    if (!p || !q) throw new Error("Completa los dos números primos."); 
    currentKeys = generateKeys(p, q, e); 
    renderKeyParameters(currentKeys); 
    renderSteps(byId("keySteps"), buildKeySteps(currentKeys)); 
    showMessage(byId("keyMessage"), "Las claves se generaron correctamente.", "success"); 
    showPrimeStatus("✓ p y q son números primos.", "success"); 
    updateKeyInfo(); 
  } catch (error) { 
    currentKeys = null; 
    byId("keyResults").className = "key-result empty-state"; 
    byId("keyResults").textContent = "No se pudieron generar las claves."; 
    byId("keySteps").textContent = "Corrige los parámetros para visualizar el procedimiento."; 
    byId("keyMessage").textContent = ""; 
    byId("keyMessage").className = "message"; 
    showPrimeStatus(error.message, "error"); 
    updateKeyInfo(); 
  }
});

byId("keyExample").addEventListener("click", () => {
  byId("primeP").value = "17"; 
  byId("primeQ").value = "19"; 
  byId("publicE").value = "5"; 
  validatePrimeInputs(); 
});

byId("primeP").addEventListener("input", validatePrimeInputs); 
byId("primeQ").addEventListener("input", validatePrimeInputs); 
setupRandomPrimeButton(); 

byId("plainText").addEventListener("input", () => {
  byId("plainCount").textContent = `${byId("plainText").value.length} / 500 caracteres`; 
});

byId("encryptForm").addEventListener("submit", event => {
  event.preventDefault(); 
  try { 
    if (!currentKeys) throw new Error("Primero genera las claves RSA."); 
    const text = byId("plainText").value; 
    const result = encryptText(text, currentKeys); 
    lastCipher = result.encrypted; 
    const output = byId("cipherOutput"); 
    output.className = "output-box"; 
    output.innerHTML = ""; 
    const wrapper = document.createElement("div"); 
    wrapper.className = "output-content"; 
    const label = document.createElement("strong"); 
    label.textContent = "Mensaje cifrado (en números)"; 
    const sequence = document.createElement("p"); 
    sequence.className = "cipher-sequence"; 
    sequence.textContent = result.encrypted.map(String).join(", "); 
    wrapper.append(label, sequence); 
    output.append(wrapper); 
    byId("copyCipher").disabled = false; 
    const steps = [ 
      {title: "Mensaje original", detail: `Texto ingresado: ${text}. Se trabajará con: ${result.normalizedText}.`}, 
      {title: "Conversión con la tabla", detail: `Valores obtenidos: ${result.values.join(", ")}. Cada letra se reemplazó por su número equivalente; el espacio vale 26.`}, 
      {title: "Aplicación de RSA", detail: `C = M^e mod n, con e = ${currentKeys.e} y n = ${currentKeys.n}.`}, 
      ...result.values.map((value, index) => ({title: `Carácter ${index + 1}`, detail: `C${index + 1} = ${value}^${currentKeys.e} mod ${currentKeys.n} = ${result.encrypted[index]}.`})), 
      {title: "Resultado final", detail: `Se generaron ${result.encrypted.length} bloques cifrados.`} 
    ];
    renderSteps(byId("encryptSteps"), steps); 
    showMessage(byId("encryptMessage"), "Mensaje cifrado correctamente.", "success"); 
  } catch (error) { 
    showMessage(byId("encryptMessage"), error.message, "error"); 
  }
});

byId("encryptExample").addEventListener("click", () => {
  byId("plainText").value = "Hola RSA"; 
  byId("plainCount").textContent = "8 / 500 caracteres"; 
});

byId("copyCipher").addEventListener("click", async () => {
  try { 
    await navigator.clipboard.writeText(lastCipher.map(String).join(", ")); 
    showMessage(byId("encryptMessage"), "Secuencia copiada al portapapeles.", "success"); 
  } catch { 
    showMessage(byId("encryptMessage"), "No se pudo copiar automáticamente.", "error"); 
  }
});

byId("pasteCipher").addEventListener("click", () => {
  if (lastCipher.length) { 
    byId("cipherText").value = lastCipher.map(String).join(", "); 
  } else { 
    showMessage(byId("decryptMessage"), "Todavía no existe un mensaje cifrado.", "error"); 
  }
});

byId("decryptForm").addEventListener("submit", event => {
  event.preventDefault(); 
  try { 
    if (!currentKeys) throw new Error("Primero genera las claves RSA."); 
    const values = parseCipherInput(byId("cipherText").value); 
    const result = decryptValues(values, currentKeys); 
    const output = byId("plainOutput"); 
    output.className = "output-box"; 
    output.innerHTML = ""; 
    const wrapper = document.createElement("div"); 
    wrapper.className = "output-content"; 
    const label = document.createElement("strong"); 
    label.textContent = "Mensaje original recuperado"; 
    const recovered = document.createElement("p"); 
    recovered.className = "recovered-text"; 
    recovered.textContent = result.text; 
    const numericValues = document.createElement("p"); 
    numericValues.textContent = `Valores recuperados de la tabla: ${result.decrypted.join(", ")}`; 
    wrapper.append(label, recovered, numericValues); 
    output.append(wrapper); 
    const steps = [ 
      {title: "Lectura del mensaje cifrado", detail: `Se recibieron ${values.length} bloques numéricos.`}, 
      {title: "Aplicación de la clave privada", detail: `M = C^d mod n, con d = ${currentKeys.d} y n = ${currentKeys.n}.`}, 
      ...values.map((value, index) => ({title: `Bloque ${index + 1}`, detail: `M${index + 1} = ${value}^${currentKeys.d} mod ${currentKeys.n} = ${result.decrypted[index]}.`})), 
      {title: "Conversión con la tabla", detail: `Valores recuperados: ${result.decrypted.join(", ")}. Cada número se reemplazó por su letra equivalente.`}, 
      {title: "Mensaje recuperado", detail: `Texto original: ${result.text}.`} 
    ];
    renderSteps(byId("decryptSteps"), steps); 
    showMessage(byId("decryptMessage"), "Mensaje recuperado correctamente.", "success"); 
  } catch (error) { 
    byId("plainOutput").textContent = "No se pudo recuperar un mensaje válido."; 
    showMessage(byId("decryptMessage"), error.message, "error"); 
  }
});

byId("modForm").addEventListener("submit", event => {
  event.preventDefault(); 
  try { 
    const a = BigInt(byId("modA").value); 
    const m = BigInt(byId("modM").value); 
    if (m <= 0n) throw new Error("El módulo debe ser mayor que cero."); 
    const cociente = a / m; 
    const residuo = ((a % m) + m) % m; 
    byId("modResult").textContent = `${a} mod ${m} = ${residuo}`; 
    renderSteps(byId("modSteps"), [ 
      {
        title: "Identificar los valores.", 
        detail: `El número a es ${a} y el módulo m es ${m}.` 
      },
      {
        title: "Realizar la división entera.", 
        detail: `${a} = ${m} × ${cociente} + ${a % m}.` 
      },
      {
        title: "Identificar el residuo.", 
        detail: `El residuo positivo es ${residuo}.` 
      },
      {
        title: "Obtener el resultado final.", 
        detail: `${a} mod ${m} = ${residuo}.` 
      }
    ]);
  } catch (error) { 
    byId("modResult").textContent = error.message; 
    byId("modSteps").innerHTML = ""; 
  }
});

byId("gcdForm").addEventListener("submit", event => {
  event.preventDefault(); 
  try { 
    const a = BigInt(byId("gcdA").value); 
    const b = BigInt(byId("gcdB").value); 
    if (a === 0n && b === 0n) { 
      throw new Error("El MCD de 0 y 0 no está definido."); 
    }
    const result = gcdWithSteps(a < 0n ? -a : a, b < 0n ? -b : b); 
    byId("gcdResult").textContent = `MCD(${a}, ${b}) = ${result.gcd}`; 
    const steps = result.steps.map((step, index) => ({ 
      title: `División ${index + 1}`, 
      detail: `${step.a} = ${step.q} × ${step.b} + ${step.r}` 
    }));
    steps.push({ 
      title: "Encontrar el MCD.", 
      detail: `El último residuo diferente de cero es ${result.gcd}. Por tanto, MCD(${a}, ${b}) = ${result.gcd}.` 
    });
    renderSteps(byId("gcdSteps"), steps); 
  } catch (error) { 
    byId("gcdResult").textContent = error.message; 
    byId("gcdSteps").innerHTML = ""; 
  }
});

byId("congruenceForm").addEventListener("submit", event => {
  event.preventDefault(); 
  try { 
    const a = BigInt(byId("congA").value); 
    const b = BigInt(byId("congB").value); 
    const m = BigInt(byId("congM").value); 
    if (m <= 0n) throw new Error("El módulo debe ser mayor que cero."); 
    const d = gcd(a, m); 
    const steps = [ 
      {
        title: "Identificar la congruencia.", 
        detail: `${a}x ≡ ${b} (mod ${m}).` 
      },
      {
        title: "Calcular el máximo común divisor.", 
        detail: `MCD(${a}, ${m}) = ${d}.` 
      }
    ];
    if (b % d !== 0n) { 
      steps.push({ 
        title: "Comprobar la existencia de soluciones.", 
        detail: `${b} no es divisible entre ${d}, por lo tanto, la congruencia no tiene solución.` 
      });
      byId("congruenceResult").textContent = "La congruencia no tiene solución."; 
      renderSteps(byId("congruenceSteps"), steps); 
      return; 
    }
    const reducedA = a / d; 
    const reducedB = b / d; 
    const reducedM = m / d; 
    steps.push({ 
      title: "Simplificar la congruencia.", 
      detail: `${reducedA}x ≡ ${reducedB} (mod ${reducedM}). Se dividieron los tres valores entre ${d}.` 
    });
    let x0 = 0n; 
    if (reducedM === 1n) { 
      x0 = 0n; 
    } else { 
      const inverseResult = modInverse(reducedA, reducedM); 
      x0 = ((inverseResult.inverse * reducedB) % reducedM + reducedM) % reducedM; 
      steps.push({ 
        title: "Calcular el inverso modular.", 
        detail: `El inverso de ${reducedA} módulo ${reducedM} es ${inverseResult.inverse}.` 
      });
    }
    steps.push({ 
      title: "Calcular la primera solución.", 
      detail: `x ≡ ${x0} (mod ${reducedM}).` 
    });
    const solutions = []; 
    for (let k = 0n; k < d; k++) { 
      solutions.push(x0 + k * reducedM); 
    }
    steps.push({ 
      title: "Obtener todas las soluciones.", 
      detail: `Las soluciones módulo ${m} son: ${solutions.join(", ")}.` 
    });
    byId("congruenceResult").textContent = `Soluciones: ${solutions.join(", ")}`; 
    renderSteps(byId("congruenceSteps"), steps); 
  } catch (error) { 
    byId("congruenceResult").textContent = error.message; 
    byId("congruenceSteps").innerHTML = ""; 
  }
});

byId("inverseForm").addEventListener("submit", event => {
  event.preventDefault(); 
  try { 
    const a = BigInt(byId("invA").value); 
    const m = BigInt(byId("invM").value); 
    const result = modInverse(a, m); 
    const verification = ((a * result.inverse) % m + m) % m; 
    byId("inverseResult").textContent = `${a}⁻¹ mod ${m} = ${result.inverse} | Comprobación: ${verification}`; 
    const steps = result.steps.map((step, index) => ({ 
      title: `División ${index + 1}`, 
      detail: `${step.a} = ${step.q} × ${step.b} + ${step.r}` 
    }));
    steps.push({ 
      title: "Obtener el inverso modular.", 
      detail: `El inverso de ${a} módulo ${m} es ${result.inverse}, porque (${a} × ${result.inverse}) mod ${m} = ${verification}.` 
    });
    renderSteps(byId("inverseSteps"), steps); 
  } catch (error) { 
    byId("inverseResult").textContent = error.message; 
    byId("inverseSteps").innerHTML = ""; 
  }
});

const mathTabs = document.querySelectorAll(".math-tab");
const mathContents = document.querySelectorAll(".math-tab-content");

mathTabs.forEach(tab => {
  tab.addEventListener("click", () => {
    const selectedTab = tab.dataset.mathTab;
    mathTabs.forEach(button => {
      const isActive = button === tab;
      button.classList.toggle("active", isActive);
      button.setAttribute("aria-selected", String(isActive));
    });
    mathContents.forEach(content => {
      const isSelected = content.dataset.mathContent === selectedTab;
      content.hidden = !isSelected;
      content.classList.toggle("active", isSelected);
    });
  });
});

const learnTabs = document.querySelectorAll(".learn-tab");
const learnContents = document.querySelectorAll(".learn-content");

learnTabs.forEach(tab => {
  tab.addEventListener("click", () => {
    const selectedSection = tab.dataset.learnTab;
    learnTabs.forEach(button => {
      const isActive = button === tab;
      button.classList.toggle("active", isActive);
      button.setAttribute("aria-selected", String(isActive));
    });
    learnContents.forEach(content => {
      const isSelected = content.dataset.learnContent === selectedSection;
      content.hidden = !isSelected;
      content.classList.toggle("active", isSelected);
    });
  });
});

const learnTopics = document.querySelectorAll(".learn-topic");
const learnTopicContents = document.querySelectorAll(".learn-topic-content");

learnTopics.forEach(topic => {
  topic.addEventListener("click", () => {
    const selectedTopic = topic.dataset.topic;
    learnTopics.forEach(button => {
      const isActive = button === topic;
      button.classList.toggle("active", isActive);
    });
    learnTopicContents.forEach(content => {
      const isSelected = content.dataset.topicContent === selectedTopic;
      content.hidden = !isSelected;
      content.classList.toggle("active", isSelected);
    });
  });
});

updateKeyInfo(); 
validatePrimeInputs(); 